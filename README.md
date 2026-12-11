# leansphincs

[![CI](https://github.com/symbolicsoft/leansphincs-rs/actions/workflows/ci.yml/badge.svg)](https://github.com/symbolicsoft/leansphincs-rs/actions/workflows/ci.yml)

A Rust implementation of leanSPHINCS, a stateless hash-based signature scheme for Ethereum,
specified and proved secure in Lean 4 in [ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs).

- **Small:** ~1,600 lines of code that closely follow the specification definition by definition.
- **`no_std` friendly:** Verification has no dependencies and does not allocate. Signing requires
  `alloc` (and `zeroize`); enabling `std` parallelizes key generation across all available CPU cores.
- **No `unsafe`:** Enforced crate-wide with `#![forbid(unsafe_code)]`.
- **Formally verified:** 23 core verifier and Keccak primitives across 6 Anneal proof units are
  formally proved in Lean 4 directly against their captured Rust MIR.
- **Spec-tested:** Matches the Lean specification's test vectors byte for byte for both keys and
  signatures.

> **Warning:** The leanSPHINCS scheme is still under audit and may change.

## Usage

```rust
use leansphincs::{Profile, SigningKey, VerifyingKey};

// Generate a key from a 32-byte seed. In production, use a cryptographically secure RNG.
let seed = [42; 32];
let signing_key = SigningKey::from_seed(&seed, Profile::Standard);

// Messages are 36 bytes; signatures are 5,646 bytes.
let message = [7; 36];
let signature = signing_key.sign(&message).expect("signing does not fail");

// Public keys are 36 bytes.
let public_key = signing_key.verifying_key().to_bytes();
assert!(VerifyingKey::from_bytes(&public_key).verify(&message, &signature).is_ok());
```

Messages must be exactly 36 bytes. To sign arbitrary-length data, hash it to 36 bytes first.

## Sizes and security

| Property       | Value                                              |
| -------------- | -------------------------------------------------- |
| Security       | 143 bits, SUF-CMA, in the random permutation model |
| Seed           | 32 bytes                                           |
| Public key     | 36 bytes                                           |
| Message        | 36 bytes                                           |
| Signature      | 5,646 bytes                                        |
| Hash functions | Keccak-256 (Ethereum) and SHAKE256                 |

The parameters follow the specification: 18-byte hashes, FORS with 16 trees of height 10, a
3-layer hypertree (heights 5, 5, and 18 from bottom to top), and WOTS+C one-time keys with 36
chains of length 16 whose encoded digits must sum to 340.

## Profiles

A signing key only builds and uses the first 2<sup>b</sup> leaves of its top Merkle tree (out of
2<sup>18</sup> total). A smaller `b` makes key generation much faster and reduces memory usage, at
the cost of a lower lifetime signature limit. You pick the profile when generating the key;
verifiers do not need to know it.

| Profile     | `b` | Max signatures | Key generation (Keccak-f calls) | Key memory |
| ----------- | --- | -------------- | ------------------------------- | ---------- |
| `Standard`  | 10  | 340,000        | 565,258                         | 37 kB      |
| `Automated` | 18  | 32,610,000     | 144,703,488                     | 9.4 MB     |

**You must enforce the signature limit yourself.** The 143-bit security proof holds only as long as
a key signs no more messages than its profile allows. Because leanSPHINCS is stateless, this crate
does not count signatures; use `Profile::signature_limit` to query the bound.

## Features

| Feature   | Default | What it enables                                                                        |
| --------- | ------- | -------------------------------------------------------------------------------------- |
| `signing` | yes     | `SigningKey` and `Profile`. Requires `alloc` and [`zeroize`](https://docs.rs/zeroize). |
| `std`     | yes     | Parallel key generation across all available CPU cores. Implies `signing`.             |

Disable default features for `no_std` builds:

```toml
# Signer and verifier (no_std + alloc; single-threaded key generation)
leansphincs = { version = "0.1", default-features = false, features = ["signing"] }

# Verifier only (no dependencies, no allocator)
leansphincs = { version = "0.1", default-features = false }
```

With `std`, `SigningKey::from_seed` computes the top-layer WOTS+C leaf keys in parallel across
available CPU cores and waits for all threads to finish before returning. The resulting key is
identical regardless of thread count. Signing and verification always run on the calling thread.

## How it works

A signature links a message up through a tree of Merkle trees (a hypertree) to the public key:

1. Hash the message together with a randomizer `R` to select one of the 2<sup>28</sup> hypertree
   leaves and one secret leaf in each of the 16 FORS trees.
2. Open those 16 FORS secrets along with their Merkle paths. From them, anyone can reconstruct the
   FORS public key.
3. At each of the three hypertree layers, sign the hash below it (the FORS public key at layer 0,
   then the tree root of the layer below at layers 1 and 2) using a WOTS+C one-time key, and
   include the Merkle authentication path up to that layer's root.
4. The verifier checks that the reconstructed top-layer root matches the root in the public key.

During signing, the signer searches for a randomizer `R` whose top-layer leaf falls within the kept
prefix of the top tree, and for a 4-byte counter in each WOTS+C signature that makes its digits sum
to 340. Verification requires no searching and runs in at most 829 Keccak-f\[1600\] calls.

| Signature component                               | Size (bytes)        |
| ------------------------------------------------- | ------------------- |
| Randomizer `R`                                    | 18                  |
| FORS (16 × (secret + 10 siblings))                | 16 × 198 = 3,168    |
| Layer 0 (counter + 36 chain values + 5 siblings)  | 4 + 648 + 90 = 742  |
| Layer 1 (counter + 36 chain values + 5 siblings)  | 742                 |
| Layer 2 (counter + 36 chain values + 18 siblings) | 4 + 648 + 324 = 976 |
| **Total**                                         | **5,646**           |

## Security notes

- **Key material and zeroization:** Every secret is derived from the 32-byte seed. Dropping a
  `SigningKey` zeroizes both the seed and the randomizer PRF key. Temporary values left on the
  stack during signing are not zeroized.
- **Deterministic signing:** Signing uses no external randomness; the same key and message always
  produce the same signature.
- **Timing side channels:** Signing has no secret-dependent branches or memory accesses, with one
  exception: how long the randomizer search runs. That duration reveals the initial pseudorandom
  starting point, which sits slightly below the public randomizer carried in the signature.
- **Fault injection:** There are no countermeasures against fault attacks. As in other
  SPHINCS-family schemes, a fault during signing can cause a one-time key to sign a second value,
  which is enough to forge signatures.
- **Untrusted inputs:** The verifier accepts any 36-byte key, 36-byte message, and 5,646-byte
  signature without panicking.

## Formal verification

Core verifier and Keccak primitives (23 functions across 6 independent proof units under `proof/`)
are formally verified directly against their captured Rust MIR in Lean 4 using Anneal.

### Guarantees proved for every verified function

Every verified unit proves `Trusted.MirSemantics.UnitTheoremV2` over all valid inputs — all 64-bit
integers, all byte/lane arrays, and for slice primitives, **all arbitrary slice lengths and
offsets**:

- **Termination:** Every call terminates in finitely many steps (`¬ DivergesV2`), including dynamic
  loops over slices.
- **No panics or undefined behavior:** No arithmetic overflow, out-of-bounds indexing, invalid
  casts, or unwinds (`WellFormedV2`).
- **Exact specification equivalence:** Every return value or mutated output buffer matches the pure
  mathematical model in `proof/Spec/Model.lean` (`returnsExact`), mirroring
  `ethereum/lean-sphincs` (`formal/Scheme/Spec.lean`, `Keccak.lean`, and `Shake.lean` at commit
  [`164608f`](https://github.com/ethereum/lean-sphincs/commit/164608fbb6652e77625b1d024ab85a8c738d808e)).
- **Strict memory framing:** Pure and read-only functions leave caller memory completely unchanged;
  in-place mutating functions (`keccak_f`, `write_hash`, `xor_block`, `squeeze_block_at`,
  `copy_into`) modify only bytes inside the target buffer or slice and leave all other bytes and
  allocations untouched (`untouchedOutside`).

### Verified units

| Unit (`proof/units/`) | Verified Rust functions (23 total) | Upstream Lean reference | Formal guarantees |
| --- | --- | --- | --- |
| `address` (4) | `hash::adrs`, `hash::Position::adrs`, `verify::position_coords`, `verify::position` | `Spec.lean` (`adrs`, `position`) | Exact 22-byte FIPS 205 compressed `ADRSc` big-endian encoding and hypertree `(tree, leaf)` coordinate decomposition for all `usize`/`u8` inputs; caller memory unchanged. |
| `keys` (6) | `verify::VerifyingKey::from_bytes`, `verify::VerifyingKey::to_bytes`, `verify::concat_hashes`, `verify::hashes_eq`, `verify::read_hash`, `verify::write_hash` | `Spec.lean` (`verify`) | Exact 36-byte public key `(P, root)` split/encoding, 18+18 hash concatenation, exact sound-and-complete 18-byte equality, and bounds-safe 18-byte slice read/write for arbitrary slice lengths and offsets (`[0; 18]` / no-op out of bounds) with `untouchedOutside` framing. |
| `wots_digits` (3) | `verify::unpack_digits`, `verify::digits_sum`, `verify::digits_from_hash` | `Spec.lean` (`digits`, `wotsPkFromSig`) | Exact extraction of all 36 4-bit digits (`< 16`) matching big-endian `toNat h / 2^(144 - 4*(i+1)) % 16`, overflow-free exact digit sum (`≤ 540`), and `Some(digits)` iff `sum == 340`. |
| `digest` (1) | `verify::digest_fields` | `Spec.lean` (`digest`) | Exact unpacking of the 28-bit hypertree index (`< 2^28`) from bytes `20..24` and all 16 10-bit FORS leaf indices (`< 2^10`) from bytes `0..20`. |
| `keccak_f` (6) | `keccak::keccak_rc`, `keccak::keccak_theta`, `keccak::keccak_rho_pi`, `keccak::keccak_chi_iota`, `keccak::keccak_round`, `keccak::keccak_f` | `Keccak.lean` (`keccakRC`, `linear`, `round`, `keccakF1600`) | Exact equivalence of all 24 round constants, θ, ρ/π, χ/ι, single round, and the full 24-round in-place Keccak-f\[1600\] permutation, with `untouchedOutside` framing outside the 200-byte state. |
| `sponge_ops` (3) | `keccak::xor_block`, `keccak::squeeze_block_at`, `keccak::copy_into` | `Keccak.lean` (`absorbBlockWith`), `Shake.lean` (`rateBytes`) | Termination, panic-freedom, exact little-endian lane XOR (up to 17 lanes), rate-byte squeezing (up to 136 bytes), and bounded slice copying for arbitrary slice lengths and offsets, with `untouchedOutside` framing. |

### Checking the proofs

Every unit verifies with an untainted Anneal Receipt v3, zero `sorry`, only the standard Lean
axioms (`Classical.choice`, `Quot.sound`, `propext`), and independent multi-kernel replay via
`con-ron`. In an environment with `cargo-anneal` and its Lean 4 / capture toolchain configured:

```sh
./proof/verify.sh                   # verify and inspect all 6 units
./proof/verify.sh address keccak_f  # verify selected units
```

### Scope and caveats

- **Unverified code:** Verification is scoped to the 23 selected primitives above (`selected_unit`).
  Higher-level verifier composition (`keccak256`, `shake256`, `th`, `chain`, `wots_pk_from_sig`,
  `climb`, `fors_pk_from_sig`, `VerifyingKey::verify`), the 8-way batched `keccak_f_batch`,
  parallel key generation (`src/threads.rs`), and the `signing` feature (`src/sign.rs`, `zeroize`)
  are not formally verified by Anneal; they remain checked by the known-answer vectors and
  differential fuzzing against `ethereum/lean-sphincs`.
- **Model assumptions (Anneal Stage-0 Alpha / Profile v2):** Proofs target Anneal's experimental
  Profile v2 MIR semantics (caller memory, single-level references and slices, little-endian byte
  order, no Stacked/Tree Borrows aliasing model), assume callers uphold Rust's entry reference
  validity and mutable-reference disjointness invariants, and check captured Rust MIR rather than
  compiled machine code (source-to-binary correspondence is out of scope).

## Performance

Measured on an Apple M4 (4 performance cores, 6 efficiency cores) with `rustc 1.100.1`:

| Operation                    | Keccak-f calls | Single-threaded | Multi-threaded |
| ---------------------------- | -------------- | --------------- | -------------- |
| Key generation (`Standard`)  | 565,258        | 41 ms           | 8.8 ms         |
| Key generation (`Automated`) | 144,703,488    | 10.9 s          | 2.0 s          |
| Signing                      | ~76,700        | 5.7 ms          | —              |
| Verification                 | 829            | 0.11 ms         | —              |

```sh
cargo run --release --example timing                                           # Standard, multi-threaded
cargo run --release --example timing --no-default-features --features signing  # Standard, single-threaded
cargo run --release --example timing automated                                 # Automated, multi-threaded
```

Nearly all runtime is spent in Keccak-f\[1600\] (~150 ns per scalar call, ~75 ns per batched call
during signing and key generation). Everything is portable pure Rust with no `unsafe` or manual
SIMD: batched hashing stores 8 parallel states transposed by lane so the compiler auto-vectorizes
them.

## Tests

```sh
cargo test                                           # default features (a few seconds)
cargo test -- --ignored                              # includes the Automated profile (~2.5 s)
cargo test --no-default-features --features signing  # signer without threads
cargo test --no-default-features                     # verifier only
```

Test vectors come from `formal/Tests/Spec.lean` (generated by the Python reference
`evm/sphincs.py`) and cover:

- key generation and signing for a reference seed, verified byte for byte;
- a signature at the last leaf of the top tree;
- targeted negative vectors isolating individual verifier checks (invalid WOTS+C digit sum,
  one-bit mismatch in the final root);
- a `Profile::Automated` key and signature generated with the Python reference;
- a randomizer search generated with the Python reference that exercises multi-byte carry
  propagation and rejects the first unkept top-layer leaf;
- bit-flip tests covering every byte of a signature, message, and public key.

CI also runs a differential fuzz suite (`fuzz/diff.py`) against the latest `main` of
[ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs) (`evm/sphincs.py`), checking
hundreds of randomized `Standard` and `Automated` key generations, signatures, and valid/tampered
verifications byte for byte across all feature builds.

This crate follows `formal/Scheme/Spec.lean` at commit
[`164608f`](https://github.com/ethereum/lean-sphincs/commit/164608fbb6652e77625b1d024ab85a8c738d808e).

## Code layout

| File                      | Contents                                                                |
| ------------------------- | ----------------------------------------------------------------------- |
| `src/params.rs`           | Scheme parameters and derived byte lengths.                             |
| `src/keccak.rs`           | Scalar and 8-way batched Keccak-f\[1600\], Keccak-256, and SHAKE256.    |
| `src/hash.rs`             | Tweakable hash (`th`), compressed addresses (`ADRS`), and `Position`.   |
| `src/verify.rs`           | Verifier and primitives shared with the signer.                         |
| `src/sign.rs`             | Key generation and signing (`signing` feature).                         |
| `src/threads.rs`          | Thread pool helper for parallel key generation (`std` feature).         |
| `proof/Spec/Model.lean`   | Pure Lean 4 reference model matching `ethereum/lean-sphincs`.           |
| `proof/Proof/Common.lean` | Shared Anneal MIR semantic and symbolic-execution proof helpers.        |
| `proof/units/*/`          | Per-unit Anneal requests, specifications, and Lean 4 proofs (`6` units). |
| `proof/verify.sh`         | Script to run `cargo anneal verify` and `inspect` across all units.     |

Function names and ordering match `formal/Scheme/Spec.lean` so the Rust code and Lean specification
can be read side by side.

## License

Licensed under either of MIT or Apache-2.0, at your option.
