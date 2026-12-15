#!/bin/sh
# Only the derived Rust Hash trait (unrelated to signature verification) is excluded.
set -eu
cd "$(dirname "$0")/.."

version='aeneas nightly-2026.12.12-b89ab1e'
if [ "$(aeneas -version)" != "$version" ]; then
    echo "Expected $version and its bundled charon on PATH" >&2
    exit 1
fi

out=target/aeneas
mkdir -p "$out"
charon cargo --preset=aeneas --sysroot default --dest-file "$out/generated.llbc" \
    --start-from crate::verify \
    --exclude 'crate::verify::{impl core::hash::Hash for crate::verify::VerifyingKey}' \
    --start-from crate::params::SIGNATURE_LEN \
    --start-from crate::params::MESSAGE_LEN \
    --start-from crate::params::PUBLIC_KEY_LEN \
    --start-from crate::params::T \
    --start-from crate::params::W \
    --start-from crate::params::FRAME \
    -- --lib --locked --no-default-features
aeneas -backend lean -warnings-as-errors -no-progress-bar -dest "$out" "$out/generated.llbc"
if [ "${1:-}" = --check ]; then
    diff -u formal/Generated.lean "$out/Generated.lean"
else
    cp "$out/Generated.lean" formal/Generated.lean
fi
