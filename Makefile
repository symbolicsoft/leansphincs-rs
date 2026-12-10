.PHONY: build lint fuzz

SPEC_REPO ?= https://github.com/ethereum/lean-sphincs.git
SPEC_BRANCH ?= main
DEFAULT_SPEC_DIR := fuzz/target/lean-sphincs
SPEC_DIR ?= $(DEFAULT_SPEC_DIR)
FUZZ_VENV ?= fuzz/target/venv
PYTHON ?= python3
FUZZ_SEED ?=
FUZZ_ARGS ?=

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
		$(PYTHON) -m venv "$(FUZZ_VENV)" && \
		"$(FUZZ_VENV)/bin/pip" install --quiet --disable-pip-version-check pycryptodome; \
	fi
	"$(FUZZ_VENV)/bin/python" fuzz/diff.py \
		--spec-dir "$(SPEC_DIR)" \
		--rust-std fuzz/target/std/release/leansphincs-diff \
		--rust-signing fuzz/target/signing/release/leansphincs-diff \
		--rust-verifier fuzz/target/verifier/release/leansphincs-diff \
		$(if $(strip $(FUZZ_SEED)),--seed "$(strip $(FUZZ_SEED))") \
		$(FUZZ_ARGS)
