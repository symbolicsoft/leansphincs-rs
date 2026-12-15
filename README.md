# leansphincs

[![CI](https://github.com/symbolicsoft/leansphincs-rs/actions/workflows/ci.yml/badge.svg)](https://github.com/symbolicsoft/leansphincs-rs/actions/workflows/ci.yml)

A Rust implementation of leanSPHINCS, a stateless hash-based signature scheme for Ethereum,
specified and proved secure in Lean 4 in [ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs).

- **Small:** ~800 lines of code that closely follow the specification definition by definition.
- **`no_std` friendly:** Verification has no dependencies and does not allocate. Signing requires
  `alloc` (and `zeroize`); enabling `std` parallelizes key generation across all available CPU cores.
- **No `unsafe`:** Enforced crate-wide with `#![forbid(unsafe_code)]`.
- **Spec-tested:** Matches the Lean specification's test vectors byte for byte for both keys and
  signatures.

> **Warning:** The leanSPHINCS scheme is still under audit and may change.

## Usage

```rust
use leansphincs::{Profile, SigningKey, VerifyingKey};

// Generate a key from a 32-byte seed. In production, use a cryptographically secure RNG.
let seed = [42; 32];
let signing_key = SigningKey::from_seed(&seed, Profile::Standard);

// Messages are 40 bytes; signatures are 6,772 bytes.
let message = [7; 40];
let signature = signing_key.sign(&message).expect("signing does not fail");

// Public keys are 40 bytes.
let public_key = signing_key.verifying_key().to_bytes();
assert!(VerifyingKey::from_bytes(&public_key).verify(&message, &signature).is_ok());
```

Messages must be exactly 40 bytes. To sign arbitrary-length data, hash it to 40 bytes first.

## Sizes and security

| Property       | Value                                                          |
| -------------- | -------------------------------------------------------------- |
| Security       | 159 bits, SUF-CMA (single-user), in the random permutation model |
| Seed           | 32 bytes                                                       |
| Public key     | 40 bytes                                                       |
| Message        | 40 bytes                                                       |
| Signature      | 6,772 bytes                                                    |
| Hash functions | Keccak-256 (Ethereum) and SHAKE256                             |

The parameters follow the specification: 20-byte hashes, FORS with 17 trees of height 10, a
3-layer hypertree (heights 5, 5, and 20 from bottom to top), and WOTS+C one-time keys with 40
chains of length 16 whose encoded digits must sum to 375.

## Profiles

A signing key only builds and uses the first 2<sup>b</sup> leaves of its top Merkle tree (out of
2<sup>20</sup> total). A smaller `b` makes key generation much faster and reduces memory usage, at
the cost of a lower lifetime signature limit. You pick the profile when generating the key;
verifiers do not need to know it.

| Profile     | `b` | Max signing requests | Key generation (Keccak-f calls) | Key memory |
| ----------- | --- | -------------------- | ------------------------------- | ---------- |
| `Standard`  | 10  | 130,687              | 628,748                         | 41 kB      |
| `Automated` | 20  | 33,981,680           | 643,825,664                     | 41.9 MB    |

**You must enforce the signature limit yourself.** The 159-bit security proof holds only as long as
a key serves no more signing requests than its profile allows (including repeated messages and
requests that return an error). Because leanSPHINCS is stateless, this crate does not count
signatures; use `Profile::signature_limit` to query the bound.

## Features

| Feature   | Default | What it enables                                                                        |
| --------- | ------- | -------------------------------------------------------------------------------------- |
| `signing` | yes     | `SigningKey` and `Profile`. Requires `alloc` and [`zeroize`](https://docs.rs/zeroize). |
| `std`     | yes     | Parallel key generation across all available CPU cores. Implies `signing`.             |

Disable default features for `no_std` builds:

```toml
# Signer and verifier (no_std + alloc; single-threaded key generation)
leansphincs = { version = "0.2", default-features = false, features = ["signing"] }

# Verifier only (no dependencies, no allocator)
leansphincs = { version = "0.2", default-features = false }
```

With `std`, `SigningKey::from_seed` computes the top-layer WOTS+C leaf keys in parallel across
available CPU cores and waits for all threads to finish before returning. The resulting key is
identical regardless of thread count. Signing and verification always run on the calling thread.

## How it works

A signature links a message up through a tree of Merkle trees (a hypertree) to the public key:

1. Hash the message together with a randomizer `R` to select one of the 2<sup>30</sup> hypertree
   leaves and one secret leaf in each of the 17 FORS trees.
2. Open those 17 FORS secrets along with their Merkle paths. From them, anyone can reconstruct the
   FORS public key.
3. At each of the three hypertree layers, sign the hash below it (the FORS public key at layer 0,
   then the tree root of the layer below at layers 1 and 2) using a WOTS+C one-time key, and
   include the Merkle authentication path up to that layer's root.
4. The verifier checks that the reconstructed top-layer root matches the root in the public key.

During signing, the signer searches for a randomizer `R` whose top-layer leaf falls within the kept
prefix of the top tree, and for a 4-byte counter in each WOTS+C signature that makes its digits sum
to 375. Verification requires no searching and runs in at most 920 Keccak-f\[1600\] calls.

| Signature component                               | Size (bytes)          |
| ------------------------------------------------- | --------------------- |
| Randomizer `R`                                    | 20                    |
| FORS (17 × (secret + 10 siblings))                | 17 × 220 = 3,740      |
| Layer 0 (counter + 40 chain values + 5 siblings)  | 4 + 800 + 100 = 904   |
| Layer 1 (counter + 40 chain values + 5 siblings)  | 904                   |
| Layer 2 (counter + 40 chain values + 20 siblings) | 4 + 800 + 400 = 1,204 |
| **Total**                                         | **6,772**             |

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
- **Untrusted inputs:** The verifier accepts any 40-byte key, 40-byte message, and 6,772-byte
  signature without panicking.

## Performance

Measured on an Apple M4 (4 performance cores, 6 efficiency cores) with `rustc 1.100`:

| Operation                    | Keccak-f calls | Single-threaded | Multi-threaded |
| ---------------------------- | -------------- | --------------- | -------------- |
| Key generation (`Standard`)  | 628,748        | 47 ms           | 11 ms          |
| Key generation (`Automated`) | 643,825,664    | 47.5 s          | 8.8 s          |
| Signing                      | ~84,900        | 6.6 ms          | —              |
| Verification                 | 920            | 0.14 ms         | —              |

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
cargo test -- --ignored                              # includes the Automated profile (~11 s)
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
[`27c690a`](https://github.com/ethereum/lean-sphincs/commit/27c690a43fef4df2077002ab50bbbd0fd5c79f49).

## Lean equivalence proofs

[`Equivalence.verifier`](formal/Equivalence/Statements/Verifier.lean) proves that the Aeneas translation of
`VerifyingKey::from_bytes` followed by `verify` terminates and agrees with upstream
`Spec.verify` for every 40-byte public key, 40-byte message, and 6,772-byte signature.
The proof covers acceptance, rejection, and the concrete Keccak-256 implementation.
It targets the verifier built with `--no-default-features`. Signing and key generation
are outside its scope. See [proof setup and assumptions](formal/README.md) to run `make proof`.

## Code layout

| File             | Contents                                                              |
| ---------------- | --------------------------------------------------------------------- |
| `src/params.rs`  | Scheme parameters and derived byte lengths.                           |
| `src/keccak.rs`  | Scalar and 8-way batched Keccak-f\[1600\], Keccak-256, and SHAKE256.  |
| `src/hash.rs`    | Tweakable hash (`th`), compressed addresses (`ADRS`), and `Position`. |
| `src/verify.rs`  | Verifier and primitives shared with the signer.                       |
| `src/sign.rs`    | Key generation and signing (`signing` feature).                       |
| `src/threads.rs` | Thread pool helper for parallel key generation (`std` feature).       |

Function names and ordering match `formal/Scheme/Spec.lean` so the Rust code and Lean specification
can be read side by side.

## License

Licensed under either of MIT or Apache-2.0, at your option.
