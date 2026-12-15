"""Check or refresh the formal build record from the local sources and Lake pins."""

import argparse
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def record():
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    revs = {pkg["name"]: pkg["rev"] for pkg in manifest["packages"]}
    pin = ROOT / manifest["packagesDir"] / "aeneas" / "charon-pin"
    charon, = (line for line in pin.read_text().splitlines() if line and not line.startswith("#"))

    # Include relative paths so moving a module changes the digest. Omit editor
    # scratch files at the package root and all downloaded/build artifacts.
    paths = [ROOT / name for name in (
        "Generated.lean", "Equivalence.lean", "AxiomsCheck.lean", "StatementsCheck.lean",
        "lean-toolchain", "lakefile.toml", "lake-manifest.json", "extract.sh",
    )]
    paths.extend((ROOT / "Equivalence").rglob("*.lean"))
    digest = hashlib.sha256()
    for path in sorted(paths):
        digest.update(path.relative_to(ROOT).as_posix().encode() + b"\0")
        digest.update(hashlib.sha256(path.read_bytes()).digest())

    return (
        f"lean {(ROOT / 'lean-toolchain').read_text().strip()}\n"
        f"lean-sphincs {revs['leansphincs']}\n"
        f"aeneas {revs['aeneas']}\n"
        f"charon {charon}\n"
        f"sha256 {digest.hexdigest()}\n"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="record a successful build")
    args = parser.parse_args()
    built = ROOT / "BUILT"
    expected = record()
    if args.write:
        built.write_text(expected)
    elif not built.is_file() or built.read_text() != expected:
        raise SystemExit("formal/BUILT is stale. Run 'make proof-update' and review the diff.")
