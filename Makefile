.PHONY: build lint fuzz release proof proof-update

SPEC_REPO ?= https://github.com/ethereum/lean-sphincs.git
SPEC_BRANCH ?= main
DEFAULT_SPEC_DIR := fuzz/target/lean-sphincs
SPEC_DIR ?= $(DEFAULT_SPEC_DIR)
FUZZ_VENV ?= fuzz/target/venv
PYTHON ?= python3
FUZZ_SEED ?=
FUZZ_ARGS ?=
VERSION ?=
RELEASE_BRANCH ?= main
DRY_RUN ?=

build:
	cargo build --locked --release
	cargo build --locked --release --no-default-features --features signing
	cargo build --locked --release --no-default-features

lint:
	cargo fmt --check
	cargo clippy --locked --all-targets -- -D warnings
	cargo clippy --locked --all-targets --no-default-features --features signing -- -D warnings
	cargo clippy --locked --all-targets --no-default-features -- -D warnings
	cargo fmt --manifest-path fuzz/Cargo.toml --check
	cargo clippy --manifest-path fuzz/Cargo.toml --locked --all-targets -- -D warnings
	cargo clippy --manifest-path fuzz/Cargo.toml --locked --all-targets --no-default-features --features signing -- -D warnings
	cargo clippy --manifest-path fuzz/Cargo.toml --locked --all-targets --no-default-features -- -D warnings
	RUSTDOCFLAGS="-D warnings" cargo doc --locked --no-deps --document-private-items
	RUSTDOCFLAGS="-D warnings" cargo doc --locked --no-deps --document-private-items --no-default-features
	$(PYTHON) -m py_compile fuzz/diff.py

proof:
	./formal/extract.sh --check
	cd formal && lake build
	$(PYTHON) formal/scripts/built.py

proof-update:
	./formal/extract.sh
	cd formal && lake build
	$(PYTHON) formal/scripts/built.py --write

fuzz:
	@if [ "$(SPEC_DIR)" = "$(DEFAULT_SPEC_DIR)" ]; then \
		if [ -d "$(SPEC_DIR)/.git" ]; then \
			git -C "$(SPEC_DIR)" fetch --depth 1 origin "$(SPEC_BRANCH)" && \
			git -C "$(SPEC_DIR)" reset --hard FETCH_HEAD; \
		else \
			mkdir -p "$$(dirname "$(SPEC_DIR)")" && \
			git clone --depth 1 --branch "$(SPEC_BRANCH)" "$(SPEC_REPO)" "$(SPEC_DIR)"; \
		fi; \
	fi
	cargo build --manifest-path fuzz/Cargo.toml --locked --release --target-dir fuzz/target/std
	cargo build --manifest-path fuzz/Cargo.toml --locked --release --no-default-features --features signing --target-dir fuzz/target/signing
	cargo build --manifest-path fuzz/Cargo.toml --locked --release --no-default-features --target-dir fuzz/target/verifier
	@if ! "$(FUZZ_VENV)/bin/python" -c "from Crypto.Hash import keccak" >/dev/null 2>&1; then \
		$(PYTHON) -m venv --clear "$(FUZZ_VENV)" && \
		"$(FUZZ_VENV)/bin/pip" install --quiet --disable-pip-version-check pycryptodome; \
	fi
	"$(FUZZ_VENV)/bin/python" fuzz/diff.py \
		--spec-dir "$(SPEC_DIR)" \
		--rust-std fuzz/target/std/release/leansphincs-diff \
		--rust-signing fuzz/target/signing/release/leansphincs-diff \
		--rust-verifier fuzz/target/verifier/release/leansphincs-diff \
		$(if $(strip $(FUZZ_SEED)),--seed "$(strip $(FUZZ_SEED))") \
		$(FUZZ_ARGS)

# Bump version across the codebase, verify, publish to crates.io, tag, and create a GitHub release.
# Usage: make release [VERSION=0.2.0] [DRY_RUN=1] [RELEASE_BRANCH=main]
define RELEASE_SCRIPT
import os
import pathlib
import re
import shlex
import shutil
import subprocess
import sys

VERSION_FILES = [
    pathlib.Path("Cargo.toml"),
    pathlib.Path("Cargo.lock"),
    pathlib.Path("fuzz/Cargo.toml"),
    pathlib.Path("fuzz/Cargo.lock"),
    pathlib.Path("README.md"),
]
SEMVER_RE = re.compile(
    r"^(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)"
    r"(?:-[0-9A-Za-z-]+(?:\.[0-9A-Za-z-]+)*)?"
    r"(?:\+[0-9A-Za-z-]+(?:\.[0-9A-Za-z-]+)*)?\Z"
)
PKG_SECTION_RE = re.compile(r"(?ms)^\[package\]\n(.*?)(?=^\[|\Z)")
PKG_VERSION_RE = re.compile(r'(?m)^(version\s*=\s*")([^"]+)(")')
README_DEP_RE = re.compile(r'(leansphincs\s*=\s*\{\s*version\s*=\s*")[^"]+(")')


def die(msg):
    print(f"release: error: {msg}", file=sys.stderr)
    sys.exit(1)


def step(msg):
    print(f"\n==> {msg}", flush=True)


def run(cmd, *, capture=False, check=True):
    if not capture:
        print("  +", " ".join(shlex.quote(c) for c in cmd), flush=True)
    proc = subprocess.run(cmd, text=True, capture_output=capture)
    if check and proc.returncode != 0:
        if capture and proc.stderr:
            print(proc.stderr.strip(), file=sys.stderr)
        die(f"command failed ({proc.returncode}): {' '.join(cmd)}")
    return proc


def read_package_version(path):
    text = path.read_text(encoding="utf-8")
    sec = PKG_SECTION_RE.search(text)
    if not sec:
        die(f"missing [package] section in {path}")
    ver = PKG_VERSION_RE.search(sec.group(1))
    if not ver:
        die(f"missing [package].version in {path}")
    return ver.group(2)


def set_package_version(path, new_version):
    text = path.read_text(encoding="utf-8")
    sec = PKG_SECTION_RE.search(text)
    if not sec:
        die(f"missing [package] section in {path}")
    updated, count = PKG_VERSION_RE.subn(rf"\g<1>{new_version}\g<3>", sec.group(1), count=1)
    if count != 1:
        die(f"could not update [package].version in {path}")
    path.write_text(text[: sec.start(1)] + updated + text[sec.end(1) :], encoding="utf-8")


def set_readme_version(path, req_version):
    text = path.read_text(encoding="utf-8")
    updated, count = README_DEP_RE.subn(rf"\g<1>{req_version}\g<2>", text)
    if count == 0:
        die(f"no leansphincs dependency snippets found in {path}")
    path.write_text(updated, encoding="utf-8")


def main():
    dry_run = bool(os.environ.get("DRY_RUN", "").strip())
    branch_want = os.environ.get("RELEASE_BRANCH", "main").strip() or "main"
    make_bin = os.environ.get("MAKE", "make")

    for tool in ("git", "cargo", "gh"):
        if shutil.which(tool) is None:
            die(f"required tool not found in PATH: {tool}")

    current = read_package_version(pathlib.Path("Cargo.toml"))
    raw_version = os.environ.get("VERSION", "").strip()
    if not raw_version:
        if not sys.stdin.isatty():
            die(f"set VERSION=X.Y.Z (current: {current})")
        try:
            raw_version = input(f"New version (current: {current}): ").strip()
        except EOFError:
            die("no version provided")

    new_version = raw_version[1:] if raw_version.startswith("v") else raw_version
    match = SEMVER_RE.match(new_version)
    if not match:
        die(f"invalid SemVer version: {raw_version!r}")
    if new_version == current:
        die(f"version is already {current}")

    major, minor = int(match.group(1)), int(match.group(2))
    is_prerelease = "-" in new_version
    readme_req = new_version.split("+", 1)[0] if is_prerelease else f"{major}.{minor}"
    tag = f"v{new_version}"

    step(f"Pre-flight checks for {current} -> {new_version} (tag {tag})" + (" [DRY RUN]" if dry_run else ""))

    branch = run(["git", "rev-parse", "--abbrev-ref", "HEAD"], capture=True).stdout.strip()
    if branch != branch_want:
        msg = f"current branch is {branch!r}, expected {branch_want!r} (override with RELEASE_BRANCH={branch})"
        if dry_run:
            print(f"  [dry-run] warning: {msg}")
        else:
            die(msg)

    dirty = run(["git", "status", "--porcelain", "--untracked-files=no"], capture=True).stdout.strip()
    if dirty:
        if dry_run:
            print("  [dry-run] warning: working tree has uncommitted changes to tracked files")
        else:
            die("working tree has uncommitted changes to tracked files; commit or stash them first")

    if run(["git", "rev-parse", "-q", "--verify", f"refs/tags/{tag}"], capture=True, check=False).returncode == 0:
        die(f"git tag {tag} already exists locally")

    if not dry_run:
        gh_check = run(["gh", "repo", "view", "--json", "nameWithOwner"], capture=True, check=False)
        if gh_check.returncode != 0:
            detail = (gh_check.stderr or gh_check.stdout).strip()
            if detail:
                print(detail, file=sys.stderr)
            env_vars = [v for v in ("GH_TOKEN", "GITHUB_TOKEN") if os.environ.get(v)]
            if env_vars:
                vars_str = "/".join(env_vars)
                die(
                    f"GitHub CLI authentication failed ({vars_str} is set in the environment and overrides stored "
                    f"credentials; update it or `unset {' '.join(env_vars)}` and run `gh auth login`)"
                )
            die("GitHub CLI is not authenticated (run `gh auth login`)")
        run(["git", "fetch", "origin", branch_want, "--tags"])
        behind = int(run(["git", "rev-list", "--count", f"HEAD..origin/{branch_want}"], capture=True).stdout.strip())
        if behind > 0:
            die(f"local {branch_want} is {behind} commit(s) behind origin/{branch_want}; pull or rebase first")
        remote_tag = run(["git", "ls-remote", "--tags", "origin", f"refs/tags/{tag}"], capture=True).stdout.strip()
        if remote_tag:
            die(f"git tag {tag} already exists on origin")

    backups = {p: p.read_bytes() for p in VERSION_FILES}
    committed = False

    def restore():
        for p, data in backups.items():
            p.write_bytes(data)

    try:
        step(f"Updating version to {new_version} (README requirement: {readme_req})")
        set_package_version(pathlib.Path("Cargo.toml"), new_version)
        set_package_version(pathlib.Path("fuzz/Cargo.toml"), new_version)
        set_readme_version(pathlib.Path("README.md"), readme_req)
        run(["cargo", "update", "--offline", "-p", "leansphincs"])
        run(["cargo", "update", "--manifest-path", "fuzz/Cargo.toml", "--offline", "-p", "leansphincs", "-p", "leansphincs-diff"])

        step("Running lints, test suites, and package verification")
        run([make_bin, "lint"])
        run(["cargo", "test", "--locked"])
        run(["cargo", "test", "--locked", "--no-default-features", "--features", "signing"])
        run(["cargo", "test", "--locked", "--no-default-features"])
        if dry_run:
            run(["cargo", "package", "--locked", "--allow-dirty", "--offline"])
        else:
            run(["cargo", "publish", "--dry-run", "--locked", "--allow-dirty"])

        step("Version bump diff")
        run(["git", "diff", "--", *(str(p) for p in VERSION_FILES)])

        gh_cmd = ["gh", "release", "create", tag, "--verify-tag", "--title", tag, "--generate-notes"]
        if is_prerelease:
            gh_cmd.append("--prerelease")

        if dry_run:
            step("Dry run complete; would execute:")
            for cmd in (
                ["git", "add", "--", *(str(p) for p in VERSION_FILES)],
                ["git", "commit", "-m", f"Release {tag}"],
                ["cargo", "publish", "--locked"],
                ["git", "tag", "-a", tag, "-m", f"Release {tag}"],
                ["git", "push", "origin", branch, f"refs/tags/{tag}"],
                gh_cmd,
            ):
                print("  ", " ".join(shlex.quote(c) for c in cmd))
            return

        print(f"\nReady to release leansphincs {new_version} ({tag}):")
        print(f"  1. Commit version bump on {branch}")
        print("  2. Publish leansphincs to crates.io (irreversible)")
        print(f"  3. Create annotated tag {tag} and push to origin")
        print(f"  4. Create GitHub release {tag}")
        try:
            answer = input("Proceed? [y/N] ").strip().lower()
        except EOFError:
            answer = ""
        if answer not in ("y", "yes"):
            print("Aborted; restoring modified files.")
            restore()
            sys.exit(1)

        step(f"Committing release {tag}")
        run(["git", "add", "--", *(str(p) for p in VERSION_FILES)])
        run(["git", "commit", "-m", f"Release {tag}"])
        committed = True

        step(f"Publishing leansphincs {new_version} to crates.io")
        publish_proc = run(["cargo", "publish", "--locked"], check=False)
        if publish_proc.returncode != 0:
            print(
                f"\nrelease: cargo publish failed. Local commit was created on {branch} but NOT tagged or pushed.\n"
                f"To undo the release commit: git reset --hard HEAD~1",
                file=sys.stderr,
            )
            sys.exit(publish_proc.returncode)

        step(f"Tagging {tag} and pushing to origin")
        run(["git", "tag", "-a", tag, "-m", f"Release {tag}"])
        run(["git", "push", "origin", branch, f"refs/tags/{tag}"])

        step(f"Creating GitHub release {tag}")
        run(gh_cmd)

        print(f"\nReleased leansphincs {new_version} ({tag}) to crates.io and GitHub.")
    except BaseException:
        if not committed:
            restore()
        raise
    finally:
        if dry_run and not committed:
            restore()
            print("\nRestored files after dry run.")


main()
endef
export RELEASE_SCRIPT

release:
	@MAKE="$(MAKE)" VERSION="$(VERSION)" RELEASE_BRANCH="$(RELEASE_BRANCH)" DRY_RUN="$(DRY_RUN)" $(PYTHON) -c 'import os; exec(os.environ["RELEASE_SCRIPT"])'
