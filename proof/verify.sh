#!/usr/bin/env sh
# Verify all (or selected) Anneal proof units for `leansphincs`.
#
# Expects `cargo-anneal`, `$ANNEAL_CAPTURE`, `$ANNEAL_SYSROOT`, and `$ANNEAL_LEAN`
# to be configured in the environment (for example inside an Anneal toolchain container).
#
# Usage:
#   ./proof/verify.sh                     # verify all 6 units
#   ./proof/verify.sh address keccak_f    # verify selected units
#   OUT_DIR=/tmp/out ./proof/verify.sh    # override artifact/receipt directory

set -eu

SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
OUT_DIR="${OUT_DIR:-${TMPDIR:-/tmp}/leansphincs-anneal-out}"
LEAN_MEMORY_MB="${LEAN_MEMORY_MB:-4096}"
MAX_INSPECTOR_OUTPUT_BYTES="${MAX_INSPECTOR_OUTPUT_BYTES:-268435456}"
OLEAN_CACHE_DIR="${OLEAN_CACHE_DIR:-}"

if [ "$#" -gt 0 ]; then
    UNITS="$*"
else
    UNITS="address keys wots_digits digest keccak_f sponge_ops"
fi

for unit in $UNITS; do
    req="$SCRIPT_DIR/units/$unit/request.json"
    if [ ! -f "$req" ]; then
        echo "error: unknown proof unit '$unit' (missing $req)" >&2
        exit 1
    fi

    unit_out="$OUT_DIR/$unit"
    mkdir -p "$unit_out"

    echo "=== Verifying unit: $unit ==="
    set -- cargo anneal verify \
        --verbose \
        --lean-memory-mb "$LEAN_MEMORY_MB" \
        --max-inspector-output-bytes "$MAX_INSPECTOR_OUTPUT_BYTES" \
        --request "$req" \
        --artifacts "$unit_out/artifacts" \
        --overwrite-artifacts \
        --receipt-out "$unit_out/receipt.json"

    if [ -n "${ANNEAL_CAPTURE:-}" ]; then set -- "$@" --capture "$ANNEAL_CAPTURE"; fi
    if [ -n "${ANNEAL_SYSROOT:-}" ]; then set -- "$@" --sysroot "$ANNEAL_SYSROOT"; fi
    if [ -n "${ANNEAL_LEAN:-}" ]; then set -- "$@" --lean "$ANNEAL_LEAN"; fi
    if [ -n "$OLEAN_CACHE_DIR" ]; then set -- "$@" --olean-cache-dir "$OLEAN_CACHE_DIR"; fi

    "$@"
    cargo anneal inspect \
        --allow-anneal-unstable=capture_alpha,mir_ast,mir_semantics \
        "$unit_out/receipt.json"
done
