#!/usr/bin/env python3
"""Differential fuzzer comparing `leansphincs` (Rust) against `ethereum/lean-sphincs` (`evm/sphincs.py`).

Checks byte-for-byte agreement on key generation, signing, and verification (both valid and
adversarial/tampered inputs) across the Standard and Automated profiles, and optionally across
all three Rust feature configurations (`std`, single-threaded `signing`, and verifier-only).
"""

from __future__ import annotations

import argparse
import hashlib
import multiprocessing
import os
import secrets
import subprocess
import sys
import time
from typing import Any

# Expected leanSPHINCS parameter sizes (must match `src/params.rs`).
SEED_LEN = 32
MSG_LEN = 36
PK_LEN = 36
SIG_LEN = 5646
N = 18
K = 16
A = 10
V = 36
T = 340
LAYERS = (5, 5, 18)

# Structural byte ranges within a 5,646-byte signature for targeted bit-flip coverage.
FORS_START = N
FORS_END = FORS_START + K * (A + 1) * N
LAYER0_START = FORS_END
LAYER0_WOTS_END = LAYER0_START + 4 + V * N
LAYER0_END = LAYER0_WOTS_END + LAYERS[0] * N
LAYER1_START = LAYER0_END
LAYER1_WOTS_END = LAYER1_START + 4 + V * N
LAYER1_END = LAYER1_WOTS_END + LAYERS[1] * N
LAYER2_START = LAYER1_END
LAYER2_WOTS_END = LAYER2_START + 4 + V * N
LAYER2_END = LAYER2_WOTS_END + LAYERS[2] * N
assert LAYER2_END == SIG_LEN

SIG_REGIONS: tuple[tuple[str, int, int], ...] = (
    ("randomizer", 0, N),
    ("fors", FORS_START, FORS_END),
    ("layer0_counter", LAYER0_START, LAYER0_START + 4),
    ("layer0_wots", LAYER0_START + 4, LAYER0_WOTS_END),
    ("layer0_path", LAYER0_WOTS_END, LAYER0_END),
    ("layer1_counter", LAYER1_START, LAYER1_START + 4),
    ("layer1_wots", LAYER1_START + 4, LAYER1_WOTS_END),
    ("layer1_path", LAYER1_WOTS_END, LAYER1_END),
    ("layer2_counter", LAYER2_START, LAYER2_START + 4),
    ("layer2_wots", LAYER2_START + 4, LAYER2_WOTS_END),
    ("layer2_path", LAYER2_WOTS_END, LAYER2_END),
)


# ---------------------------------------------------------------------------
# Deterministic derivation from a master fuzz seed (portable across Pythons)
# ---------------------------------------------------------------------------


def derive_bytes(master_seed: bytes, *parts: object, length: int) -> bytes:
    h = hashlib.shake_256()
    h.update(b"leansphincs-diff:")
    h.update(master_seed)
    for part in parts:
        encoded = str(part).encode("utf-8")
        h.update(len(encoded).to_bytes(4, "big"))
        h.update(encoded)
    return h.digest(length)


def derive_int(master_seed: bytes, *parts: object, bound: int) -> int:
    assert bound > 0
    return int.from_bytes(derive_bytes(master_seed, *parts, length=8), "big") % bound


def flip_bit(data: bytes, byte_idx: int, bit_idx: int) -> bytes:
    buf = bytearray(data)
    buf[byte_idx] ^= 1 << bit_idx
    return bytes(buf)


# ---------------------------------------------------------------------------
# Upstream `evm/sphincs.py` loader & fast-hash validation
# ---------------------------------------------------------------------------

_WORKER_SPHINCS: Any = None


def _make_fast_keccak256() -> Any:
    from Crypto.Hash import keccak  # type: ignore[import-untyped]

    new = keccak.new

    def fast_keccak256(data: bytes) -> bytes:
        return new(digest_bits=256, data=data).digest()

    return fast_keccak256


_SHAKE_256 = hashlib.shake_256


def _fast_shake256(data: bytes, length: int) -> bytes:
    return _SHAKE_256(data).digest(length)


def load_sphincs(spec_dir: str, *, verify_primitives: bool) -> Any:
    evm_dir = os.path.join(os.path.abspath(spec_dir), "evm")
    sphincs_path = os.path.join(evm_dir, "sphincs.py")
    if not os.path.isfile(sphincs_path):
        raise RuntimeError(f"could not find reference implementation at {sphincs_path}")
    if evm_dir not in sys.path:
        sys.path.insert(0, evm_dir)

    import sphincs  # type: ignore[import-not-found]

    fast_keccak256 = _make_fast_keccak256()

    if verify_primitives:
        # Check upstream parameter constants first so spec changes fail loudly.
        expected = {
            "N": N,
            "LAYERS": LAYERS,
            "K": K,
            "A": A,
            "V": V,
            "T": T,
            "MSG_LEN": MSG_LEN,
            "SIG": SIG_LEN,
            "STANDARD": 10,
            "AUTOMATED": 18,
        }
        for name, want in expected.items():
            got = getattr(sphincs, name, None)
            if got != want:
                raise RuntimeError(f"upstream sphincs.{name} = {got!r}, expected {want!r}")

        # Verify our fast Keccak-256 and SHAKE256 match upstream's pure-Python sponges
        # before swapping them in (so any upstream sponge/padding change is caught).
        orig_keccak256 = sphincs.keccak256
        orig_shake256 = sphincs.shake256
        test_inputs = [
            b"",
            b"\x00",
            b"leanSPHINCS",
            bytes(range(135)),
            bytes(range(136)),
            bytes(range(137)),
            bytes(i % 251 for i in range(300)),
        ]
        for data in test_inputs:
            if orig_keccak256(data) != fast_keccak256(data):
                raise RuntimeError(
                    f"upstream sphincs.keccak256 diverged from Keccak-256 on input of length {len(data)}"
                )
        for data in (b"", b"leanSPHINCS", bytes(range(136)), bytes(range(200))):
            for out_len in (0, 4, 18, 32, 136, 137, 200):
                if orig_shake256(data, out_len) != _fast_shake256(data, out_len):
                    raise RuntimeError(
                        f"upstream sphincs.shake256 diverged from SHAKE256 on len={len(data)}, out={out_len}"
                    )

    # Swap in C-accelerated Keccak-256 and SHAKE256, exactly as `evm/gen.py` does.
    sphincs.keccak256 = fast_keccak256
    sphincs.shake256 = _fast_shake256
    return sphincs


def _init_worker(spec_dir: str) -> None:
    global _WORKER_SPHINCS
    _WORKER_SPHINCS = load_sphincs(spec_dir, verify_primitives=False)


# ---------------------------------------------------------------------------
# Worker tasks executed in parallel with upstream `evm/sphincs.py`
# ---------------------------------------------------------------------------


def _make_off_sum_signature(
    sphincs: Any,
    sk: Any,
    msg: bytes,
    sig: bytes,
    layer: int,
    target_sum: int,
) -> bytes:
    """Re-sign a single WOTS+C layer at `target_sum != T` to test the verifier's sum check."""
    S, P, _prf, root, _b, _kept, _surrogates = sk
    index, indices = sphincs.digest(sig[:N], P, root, msg)
    cur_m = sphincs.fors_pk_from_sig(P, *sphincs.position(index, 0), indices, sig[FORS_START:FORS_END])
    at = FORS_END
    for cur_layer, height in enumerate(LAYERS):
        tree, leaf = sphincs.position(index, cur_layer)
        wots_len = 4 + V * N
        if cur_layer == layer:
            starts = sphincs.wots_secrets(P, S, cur_layer, tree, leaf)
            for counter in range(1 << 20):
                x = sphincs.digits(P, cur_layer, tree, leaf, cur_m, sphincs.be32(counter))
                if sum(x) == target_sum:
                    wots = sphincs.be32(counter) + b"".join(
                        sphincs.chain(P, cur_layer, tree, leaf, i, starts[i], 0, x[i]) for i in range(V)
                    )
                    return sig[:at] + wots + sig[at + wots_len :]
            raise RuntimeError(f"failed to find WOTS+C counter with digit sum {target_sum}")
        wots_pk = sphincs.wots_pk_from_sig(P, cur_layer, tree, leaf, cur_m, sig[at : at + wots_len])
        assert wots_pk is not None
        at += wots_len
        path = sphincs.chunks(sig[at : at + height * N], N)
        cur_m = sphincs.climb(wots_pk, leaf, path, sphincs.tree_node(P, cur_layer, tree))
        at += height * N
    raise AssertionError("unreachable")


def _run_key_job(job: dict[str, Any]) -> dict[str, Any]:
    """Run upstream `sphincs.py` keygen, signing, and per-key verify checks in a worker."""
    sphincs = _WORKER_SPHINCS
    assert sphincs is not None

    profile_name: str = job["profile"]
    key_index: int = job["key_index"]
    seed: bytes = job["seed"]
    messages: list[bytes] = job["messages"]
    master_seed: bytes = job["master_seed"]
    make_adversarial: bool = job["make_adversarial"]

    b = sphincs.STANDARD if profile_name == "standard" else sphincs.AUTOMATED
    t0 = time.monotonic()
    pk, sk = sphincs.keygen(seed, b)
    keygen_s = time.monotonic() - t0

    signed: list[tuple[bytes, bytes]] = []
    negatives: list[tuple[str, bytes, bytes, bytes, bool]] = []

    t1 = time.monotonic()
    for msg_idx, msg in enumerate(messages):
        sig = sphincs.sign(sk, msg)
        if len(sig) != SIG_LEN:
            raise RuntimeError(f"upstream sphincs.sign returned {len(sig)} bytes, expected {SIG_LEN}")
        if not sphincs.verify(pk, msg, sig):
            raise RuntimeError(
                f"upstream sphincs.verify rejected its own signature ({profile_name} key {key_index} msg {msg_idx})"
            )
        signed.append((msg, sig))

        # Targeted signature bit-flip covering every structural region in rotation.
        region_name, lo, hi = SIG_REGIONS[(key_index * len(messages) + msg_idx) % len(SIG_REGIONS)]
        byte_idx = lo + derive_int(master_seed, "flip-sig-byte", profile_name, key_index, msg_idx, bound=hi - lo)
        bit_idx = derive_int(master_seed, "flip-sig-bit", profile_name, key_index, msg_idx, bound=8)
        bad_sig = flip_bit(sig, byte_idx, bit_idx)
        negatives.append(
            (
                f"{profile_name}[{key_index}].msg[{msg_idx}].sig_flip({region_name}@{byte_idx}:{bit_idx})",
                pk,
                msg,
                bad_sig,
                sphincs.verify(pk, msg, bad_sig),
            )
        )

    if signed:
        msg0, sig0 = signed[0]

        m_byte = derive_int(master_seed, "flip-msg-byte", profile_name, key_index, bound=MSG_LEN)
        m_bit = derive_int(master_seed, "flip-msg-bit", profile_name, key_index, bound=8)
        bad_msg = flip_bit(msg0, m_byte, m_bit)
        negatives.append(
            (
                f"{profile_name}[{key_index}].msg_flip(@{m_byte}:{m_bit})",
                pk,
                bad_msg,
                sig0,
                sphincs.verify(pk, bad_msg, sig0),
            )
        )

        p_byte = derive_int(master_seed, "flip-pk-p-byte", profile_name, key_index, bound=N)
        p_bit = derive_int(master_seed, "flip-pk-p-bit", profile_name, key_index, bound=8)
        bad_pk_p = flip_bit(pk, p_byte, p_bit)
        negatives.append(
            (
                f"{profile_name}[{key_index}].pk_P_flip(@{p_byte}:{p_bit})",
                bad_pk_p,
                msg0,
                sig0,
                sphincs.verify(bad_pk_p, msg0, sig0),
            )
        )

        r_byte = N + derive_int(master_seed, "flip-pk-root-byte", profile_name, key_index, bound=N)
        r_bit = derive_int(master_seed, "flip-pk-root-bit", profile_name, key_index, bound=8)
        bad_pk_r = flip_bit(pk, r_byte, r_bit)
        negatives.append(
            (
                f"{profile_name}[{key_index}].pk_root_flip(@{r_byte}:{r_bit})",
                bad_pk_r,
                msg0,
                sig0,
                sphincs.verify(bad_pk_r, msg0, sig0),
            )
        )

        if len(signed) >= 2:
            msg1, _sig1 = signed[1]
            if msg1 != msg0:
                negatives.append(
                    (
                        f"{profile_name}[{key_index}].cross_msg",
                        pk,
                        msg1,
                        sig0,
                        sphincs.verify(pk, msg1, sig0),
                    )
                )

        if make_adversarial:
            # Off-sum WOTS+C signatures (T-1 and T+1 across layers 0, 1, 2): only the digit-sum check rejects.
            for layer in range(3):
                for delta in (-1, 1):
                    off_sig = _make_off_sum_signature(sphincs, sk, msg0, sig0, layer, T + delta)
                    py_ok = sphincs.verify(pk, msg0, off_sig)
                    if py_ok:
                        raise RuntimeError(f"upstream accepted off-sum signature (layer={layer}, sum={T + delta})")
                    negatives.append(
                        (
                            f"{profile_name}[{key_index}].wots_off_sum(layer={layer},sum={T + delta})",
                            pk,
                            msg0,
                            off_sig,
                            py_ok,
                        )
                    )

            # Forged near-root signatures: all WOTS+C sums pass, only final root equality rejects.
            S, P, prf, root, kept_b, kept, surrogates = sk
            for sample in range(3):
                bit = derive_int(master_seed, "near-root-bit", profile_name, key_index, sample, bound=8 * N)
                other_root = (int.from_bytes(root, "big") ^ (1 << bit)).to_bytes(N, "big")
                forged_sig = sphincs.sign((S, P, prf, other_root, kept_b, kept, surrogates), msg0)
                other_pk = P + other_root
                py_ok = sphincs.verify(other_pk, msg0, forged_sig)
                if py_ok:
                    raise RuntimeError(f"upstream accepted near-root forgery (bit={bit})")
                negatives.append((f"{profile_name}[{key_index}].near_root(bit={bit})", other_pk, msg0, forged_sig, py_ok))

    sign_s = time.monotonic() - t1

    return {
        "profile": profile_name,
        "key_index": key_index,
        "seed": seed,
        "pk": pk,
        "signed": signed,
        "negatives": negatives,
        "keygen_s": keygen_s,
        "sign_s": sign_s,
    }


def _run_verify_batch_job(cases: list[tuple[str, bytes, bytes, bytes]]) -> list[tuple[str, bytes, bytes, bytes, bool]]:
    sphincs = _WORKER_SPHINCS
    assert sphincs is not None
    return [(label, pk, msg, sig, sphincs.verify(pk, msg, sig)) for label, pk, msg, sig in cases]


# ---------------------------------------------------------------------------
# Persistent Rust oracle client
# ---------------------------------------------------------------------------


class RustOracle:
    def __init__(self, name: str, binary: str, *, supports_signing: bool) -> None:
        self.name = name
        self.supports_signing = supports_signing
        self._proc = subprocess.Popen(
            [binary],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            bufsize=1,
        )
        assert self._proc.stdin is not None and self._proc.stdout is not None

    def _request(self, line: str) -> str:
        assert self._proc.stdin is not None and self._proc.stdout is not None
        try:
            self._proc.stdin.write(line + "\n")
            self._proc.stdin.flush()
            resp = self._proc.stdout.readline()
        except BrokenPipeError:
            resp = ""
        if not resp:
            stderr = self._proc.stderr.read() if self._proc.stderr is not None else ""
            rc = self._proc.wait()
            raise RuntimeError(f"Rust oracle ({self.name}) exited unexpectedly with code {rc}: {stderr.strip()}")
        return resp.strip()

    def keygen(self, profile: str, seed: bytes) -> tuple[int, bytes]:
        assert self.supports_signing
        resp = self._request(f"keygen {profile} {seed.hex()}")
        id_str, pk_hex = resp.split()
        return int(id_str), bytes.fromhex(pk_hex)

    def sign(self, key_id: int, msg: bytes) -> bytes | None:
        assert self.supports_signing
        resp = self._request(f"sign {key_id} {msg.hex()}")
        parts = resp.split()
        if parts[0] == "ok":
            return bytes.fromhex(parts[1])
        if parts[0] == "err":
            return None
        raise RuntimeError(f"unexpected sign response from {self.name}: {resp!r}")

    def verify(self, pk: bytes, msg: bytes, sig: bytes) -> bool:
        resp = self._request(f"verify {pk.hex()} {msg.hex()} {sig.hex()}")
        if resp == "ok":
            return True
        if resp == "err":
            return False
        raise RuntimeError(f"unexpected verify response from {self.name}: {resp!r}")

    def clear(self) -> None:
        if self.supports_signing:
            resp = self._request("clear")
            if resp != "ok":
                raise RuntimeError(f"unexpected clear response from {self.name}: {resp!r}")

    def close(self, *, ignore_errors: bool = False) -> None:
        if self._proc.poll() is None:
            try:
                assert self._proc.stdin is not None
                self._proc.stdin.write("quit\n")
                self._proc.stdin.flush()
                self._proc.stdin.close()
            except OSError:
                pass
            try:
                rc = self._proc.wait(timeout=10)
            except subprocess.TimeoutExpired:
                self._proc.kill()
                self._proc.wait()
                if not ignore_errors:
                    raise RuntimeError(f"Rust oracle ({self.name}) timed out on quit")
                return
            if rc != 0 and not ignore_errors:
                stderr = self._proc.stderr.read() if self._proc.stderr is not None else ""
                raise RuntimeError(f"Rust oracle ({self.name}) exited with code {rc}: {stderr.strip()}")


# ---------------------------------------------------------------------------
# Cross-checking logic
# ---------------------------------------------------------------------------


class Stats:
    def __init__(self) -> None:
        self.keygens = 0
        self.signs = 0
        self.determinism_checks = 0
        self.valid_verifies = 0
        self.negative_verifies = 0


def check_key_result(
    res: dict[str, Any],
    signers: list[RustOracle],
    verifiers: list[RustOracle],
    stats: Stats,
) -> None:
    profile: str = res["profile"]
    key_index: int = res["key_index"]
    seed: bytes = res["seed"]
    py_pk: bytes = res["pk"]
    signed: list[tuple[bytes, bytes]] = res["signed"]
    negatives: list[tuple[str, bytes, bytes, bytes, bool]] = res["negatives"]

    for signer in signers:
        key_id, rs_pk = signer.keygen(profile, seed)
        if rs_pk != py_pk:
            raise AssertionError(
                f"KEYGEN MISMATCH ({signer.name}, {profile}[{key_index}], seed={seed.hex()}):\n"
                f"  python: {py_pk.hex()}\n"
                f"  rust:   {rs_pk.hex()}"
            )

        for msg_idx, (msg, py_sig) in enumerate(signed):
            rs_sig = signer.sign(key_id, msg)
            if rs_sig != py_sig:
                first_diff = next(
                    (i for i, (a, b) in enumerate(zip(py_sig, rs_sig or b"")) if a != b),
                    None,
                )
                raise AssertionError(
                    f"SIGN MISMATCH ({signer.name}, {profile}[{key_index}], msg[{msg_idx}]={msg.hex()}, "
                    f"seed={seed.hex()}, first_diff_byte={first_diff})"
                )

        if signed:
            # Determinism check on the first message of each key.
            msg0, py_sig0 = signed[0]
            rs_sig_repeat = signer.sign(key_id, msg0)
            if rs_sig_repeat != py_sig0:
                raise AssertionError(f"DETERMINISM MISMATCH ({signer.name}, {profile}[{key_index}], msg={msg0.hex()})")

        # Release key memory after checking (important for 9.4 MB Automated keys).
        signer.clear()

    stats.keygens += 1
    stats.signs += len(signed)
    if signed:
        stats.determinism_checks += 1

    # Verify every valid signature with every Rust build (`std`, `signing`, verifier-only).
    for msg_idx, (msg, sig) in enumerate(signed):
        for oracle in verifiers:
            if not oracle.verify(py_pk, msg, sig):
                raise AssertionError(
                    f"VALID VERIFY MISMATCH ({oracle.name} rejected valid {profile}[{key_index}] msg[{msg_idx}])"
                )
    stats.valid_verifies += len(signed)

    # Verify every negative/tampered test case matches Python's verdict across all Rust builds.
    for label, test_pk, test_msg, test_sig, py_ok in negatives:
        for oracle in verifiers:
            rs_ok = oracle.verify(test_pk, test_msg, test_sig)
            if rs_ok != py_ok:
                raise AssertionError(
                    f"NEGATIVE VERIFY MISMATCH ({oracle.name}, {label}): python={py_ok}, rust={rs_ok}"
                )
    stats.negative_verifies += len(negatives)


def git_head(spec_dir: str) -> str:
    env = {**os.environ, "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull}
    try:
        proc = subprocess.run(
            ["git", "-C", spec_dir, "rev-parse", "HEAD"],
            capture_output=True,
            text=True,
            check=True,
            env=env,
        )
        return proc.stdout.strip()
    except (OSError, subprocess.CalledProcessError):
        return "unknown"


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--spec-dir", required=True, help="Path to checkout of ethereum/lean-sphincs")
    parser.add_argument("--rust-std", required=True, help="Path to leansphincs-diff built with default features (std)")
    parser.add_argument("--rust-signing", help="Optional path to leansphincs-diff built without std (signing only)")
    parser.add_argument("--rust-verifier", help="Optional path to leansphincs-diff built with --no-default-features")
    parser.add_argument("--seed", help="Master fuzz seed as hex (default: fresh 128-bit random seed)")
    parser.add_argument("--standard-keys", type=int, default=32, help="Number of random Standard keys (default: 32)")
    parser.add_argument(
        "--standard-signs-per-key",
        type=int,
        default=8,
        help="Random signatures per Standard key (default: 8)",
    )
    parser.add_argument(
        "--automated-keys",
        type=int,
        default=1,
        help="Number of random Automated keys (default: 1)",
    )
    parser.add_argument(
        "--automated-signs-per-key",
        type=int,
        default=16,
        help="Random signatures per Automated key (default: 16)",
    )
    parser.add_argument(
        "--random-garbage-verifies",
        type=int,
        default=64,
        help="Completely random (pk, msg, sig) verify checks (default: 64)",
    )
    parser.add_argument(
        "--workers",
        type=int,
        default=os.cpu_count() or 1,
        help="Parallel Python worker processes (default: CPU count)",
    )
    return parser.parse_args()


def main() -> int:
    args = parse_args()
    seed_hex = args.seed.strip() if args.seed and args.seed.strip() else secrets.token_hex(16)
    master_seed = bytes.fromhex(seed_hex)
    workers = max(1, args.workers)

    spec_rev = git_head(args.spec_dir)
    print(f"leansphincs differential fuzz against ethereum/lean-sphincs @ {spec_rev}", flush=True)
    print(f"master seed: {seed_hex} (reproduce with: --seed {seed_hex})", flush=True)
    print(
        f"plan: {args.standard_keys} Standard keys x {args.standard_signs_per_key} signs, "
        f"{args.automated_keys} Automated keys x {args.automated_signs_per_key} signs, "
        f"{args.random_garbage_verifies} random garbage verifies, workers={workers}",
        flush=True,
    )

    t_start = time.monotonic()

    # Validate upstream parameter constants and Keccak-256 / SHAKE256 equivalence up front.
    load_sphincs(args.spec_dir, verify_primitives=True)
    print("verified upstream sphincs.py constants, Keccak-256, and SHAKE256", flush=True)

    # Launch persistent Rust oracle processes across requested feature builds.
    signers: list[RustOracle] = [RustOracle("std", args.rust_std, supports_signing=True)]
    if args.rust_signing:
        signers.append(RustOracle("signing", args.rust_signing, supports_signing=True))
    verifiers: list[RustOracle] = list(signers)
    if args.rust_verifier:
        verifiers.append(RustOracle("verifier-only", args.rust_verifier, supports_signing=False))

    stats = Stats()

    # Build job specifications deterministically from master_seed.
    automated_jobs: list[dict[str, Any]] = []
    for k in range(args.automated_keys):
        key_seed = derive_bytes(master_seed, "automated-seed", k, length=SEED_LEN)
        msgs = [
            derive_bytes(master_seed, "automated-msg", k, m, length=MSG_LEN)
            for m in range(args.automated_signs_per_key)
        ]
        automated_jobs.append(
            {
                "profile": "automated",
                "key_index": k,
                "seed": key_seed,
                "messages": msgs,
                "master_seed": master_seed,
                "make_adversarial": k == 0,
            }
        )

    standard_jobs: list[dict[str, Any]] = []
    for k in range(args.standard_keys):
        # Share the first random seed with Automated[0] so both profiles are tested on the same seed.
        if k == 0 and automated_jobs:
            key_seed = automated_jobs[0]["seed"]
        else:
            key_seed = derive_bytes(master_seed, "standard-seed", k, length=SEED_LEN)
        msgs = [
            derive_bytes(master_seed, "standard-msg", k, m, length=MSG_LEN)
            for m in range(args.standard_signs_per_key)
        ]
        # Include all-zero and all-0xff boundary messages on the first key if room permits.
        if k == 0 and len(msgs) >= 2:
            msgs[-2] = bytes(MSG_LEN)
            msgs[-1] = bytes([0xFF]) * MSG_LEN
        standard_jobs.append(
            {
                "profile": "standard",
                "key_index": k,
                "seed": key_seed,
                "messages": msgs,
                "master_seed": master_seed,
                "make_adversarial": k < 2,
            }
        )

    garbage_cases: list[tuple[str, bytes, bytes, bytes]] = [
        (
            f"random_garbage[{i}]",
            derive_bytes(master_seed, "garbage-pk", i, length=PK_LEN),
            derive_bytes(master_seed, "garbage-msg", i, length=MSG_LEN),
            derive_bytes(master_seed, "garbage-sig", i, length=SIG_LEN),
        )
        for i in range(args.random_garbage_verifies)
    ]

    pool = multiprocessing.Pool(
        processes=workers,
        initializer=_init_worker,
        initargs=(args.spec_dir,),
    )
    failed = False
    try:
        # On multi-core hosts, start the slow Automated keygen first so it runs concurrently
        # on 1 core while all Standard keys finish and fail fast on the remaining cores.
        automated_async = []
        if workers > 1:
            automated_async = [pool.apply_async(_run_key_job, (job,)) for job in automated_jobs]

        garbage_async = pool.apply_async(_run_verify_batch_job, (garbage_cases,)) if garbage_cases else None

        # Check Standard keys immediately as each completes (fail fast within seconds).
        standard_samples_by_idx: dict[int, tuple[bytes, bytes, bytes]] = {}
        standard_pks_by_idx: dict[int, bytes] = {}
        completed_std = 0
        for res in pool.imap_unordered(_run_key_job, standard_jobs):
            check_key_result(res, signers, verifiers, stats)
            standard_pks_by_idx[res["key_index"]] = res["pk"]
            if res["signed"]:
                standard_samples_by_idx[res["key_index"]] = (
                    res["pk"],
                    res["signed"][0][0],
                    res["signed"][0][1],
                )
            completed_std += 1
            if completed_std == 1 or completed_std % 8 == 0 or completed_std == len(standard_jobs):
                print(
                    f"  standard: {completed_std}/{len(standard_jobs)} keys matched "
                    f"({stats.signs} signs, {stats.valid_verifies} valid + {stats.negative_verifies} negative verifies, "
                    f"{time.monotonic() - t_start:.1f}s)",
                    flush=True,
                )

        if workers == 1:
            automated_async = [pool.apply_async(_run_key_job, (job,)) for job in automated_jobs]

        # Deterministic cross-key verification across Standard keys.
        standard_samples = [standard_samples_by_idx[i] for i in sorted(standard_samples_by_idx)]
        if len(standard_samples) >= 2:
            cross_cases = [
                (
                    f"standard_cross_key[{i}<-{(i + 1) % len(standard_samples)}]",
                    standard_samples[i][0],
                    standard_samples[(i + 1) % len(standard_samples)][1],
                    standard_samples[(i + 1) % len(standard_samples)][2],
                )
                for i in range(len(standard_samples))
            ]
            cross_results = pool.apply_async(_run_verify_batch_job, (cross_cases,)).get()
            for label, pk, msg, sig, py_ok in cross_results:
                for oracle in verifiers:
                    rs_ok = oracle.verify(pk, msg, sig)
                    if rs_ok != py_ok:
                        raise AssertionError(
                            f"CROSS-KEY VERIFY MISMATCH ({oracle.name}, {label}): python={py_ok}, rust={rs_ok}"
                        )
            stats.negative_verifies += len(cross_results)

        # Random garbage (pk, msg, sig) verification checks.
        if garbage_async is not None:
            for label, pk, msg, sig, py_ok in garbage_async.get():
                for oracle in verifiers:
                    rs_ok = oracle.verify(pk, msg, sig)
                    if rs_ok != py_ok:
                        raise AssertionError(
                            f"GARBAGE VERIFY MISMATCH ({oracle.name}, {label}): python={py_ok}, rust={rs_ok}"
                        )
                stats.negative_verifies += 1

        # Wait for Automated keygen(s) + signatures + cross-profile verification.
        if automated_async:
            print(
                f"waiting for {len(automated_async)} Automated key job(s) "
                f"(elapsed {time.monotonic() - t_start:.1f}s)...",
                flush=True,
            )
        for fut in automated_async:
            res = fut.get()
            check_key_result(res, signers, verifiers, stats)
            print(
                f"  automated[{res['key_index']}]: matched "
                f"(python keygen={res['keygen_s']:.1f}s, sign+verify={res['sign_s']:.1f}s)",
                flush=True,
            )
            # Same seed under Standard vs Automated must yield distinct public keys.
            if res["key_index"] == 0 and 0 in standard_pks_by_idx:
                if res["pk"] == standard_pks_by_idx[0]:
                    raise AssertionError("Standard and Automated profiles produced identical public keys for same seed")
            # Cross-profile verification: Automated sig under Standard key and vice versa.
            if standard_samples and res["signed"]:
                auto_pk = res["pk"]
                auto_msg, auto_sig = res["signed"][0]
                std_pk, std_msg, std_sig = standard_samples[0]
                cross_profile = [
                    ("cross_profile(std_pk,auto_sig)", std_pk, auto_msg, auto_sig),
                    ("cross_profile(auto_pk,std_sig)", auto_pk, std_msg, std_sig),
                ]
                for label, pk, msg, sig, py_ok in pool.apply_async(_run_verify_batch_job, (cross_profile,)).get():
                    for oracle in verifiers:
                        rs_ok = oracle.verify(pk, msg, sig)
                        if rs_ok != py_ok:
                            raise AssertionError(
                                f"CROSS-PROFILE VERIFY MISMATCH ({oracle.name}, {label}): "
                                f"python={py_ok}, rust={rs_ok}"
                            )
                    stats.negative_verifies += 1

        pool.close()
        pool.join()
    except BaseException:
        failed = True
        pool.terminate()
        pool.join()
        print(f"\nFAILED! Reproduce with: --seed {seed_hex}", file=sys.stderr, flush=True)
        raise
    finally:
        for oracle in verifiers:
            oracle.close(ignore_errors=failed)

    total_ops = stats.keygens + stats.signs + stats.determinism_checks + stats.valid_verifies + stats.negative_verifies
    elapsed = time.monotonic() - t_start
    print(
        f"OK: {total_ops} operations matched across {len(verifiers)} Rust build(s) "
        f"({stats.keygens} keygens, {stats.signs} signs, {stats.determinism_checks} determinism, "
        f"{stats.valid_verifies} valid verifies, {stats.negative_verifies} negative verifies) in {elapsed:.1f}s",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
