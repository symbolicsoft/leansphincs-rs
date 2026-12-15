# Checking Rust against leanSPHINCS

[Equivalence.lean](Equivalence.lean) imports both [Generated.lean](Generated.lean), produced by
Aeneas from this crate with default features disabled, and Ethereum's
[Scheme.Spec](https://github.com/ethereum/lean-sphincs/blob/27c690a43fef4df2077002ab50bbbd0fd5c79f49/formal/Scheme/Spec.lean).
The Lake manifest pins the upstream revision used by the crate.

## Reading the proof

Start with [the verifier statement](Equivalence/Statements/Verifier.lean) and
[the Keccak statement](Equivalence/Statements/Keccak.lean). The
[model](Equivalence/Model.lean) defines the byte representation, Rust results and
interpretation of the upstream oracle. [Equivalence.lean](Equivalence.lean) imports
both statements and all their proofs, so existing `import Equivalence` users keep
the same theorem names.

## Verifier theorem

For every 40-byte public key, 40-byte message and 6,772-byte signature,
`Equivalence.verifier` checks the composition of `VerifyingKey::from_bytes` and
`VerifyingKey::verify`. If upstream `Spec.verify` returns true the Rust result must be
`Ok(())`. Otherwise it must be `Err(InvalidSignature)`. No validity premise is imposed
on any of the bytes. The Rust API uses fixed-size arrays, so inputs of other lengths
are outside this statement.

The Aeneas notation `f x ⦃ y => P y ⦄` requires termination without a modeled panic and a
result satisfying `P`. The [model](Equivalence/Model.lean) converts Rust bytes to lists
of Lean `UInt8` and runs the upstream oracle program with the concrete Keccak-f[1600]
interpretation used by [upstream tests](https://github.com/ethereum/lean-sphincs/blob/27c690a43fef4df2077002ab50bbbd0fd5c79f49/formal/Tests/Spec.lean).
Verification uses only forward permutation queries.

| Proof | What Lean checks |
| --- | --- |
| [Verifier](Equivalence/Proof/Verifier/Composition.lean) | Public key decoding, signature slicing, all three layers, early rejection and final root comparison. |
| [Digest](Equivalence/Proof/Verifier/Digest.lean) and [digits](Equivalence/Proof/Verifier/Digits.lean) | Framing, FORS indices, tree and leaf indices, WOTS+C nibbles and the sum check. |
| [FORS](Equivalence/Proof/Verifier/Fors.lean), [WOTS+C](Equivalence/Proof/Verifier/Wots.lean) and [layer](Equivalence/Proof/Verifier/Layer.lean) | Tree openings, hash chains, address construction and Merkle authentication paths. |
| [Sponge](Equivalence/Proof/Keccak/Sponge.lean) and [permutation](Equivalence/Proof/Keccak/Permutation.lean) | Single-block fast path, multi-block absorption across slices, padding, little-endian lanes, all 24 Keccak-f rounds and digest truncation. |

`Equivalence.keccak256` covers any number of input slices, including zero. For
`L ≤ 32`, the result is the first `L` bytes of the upstream Keccak-256 digest of
their concatenation. This discharges the hash premise in the intermediate lemmas.
The final verifier theorem has no hash or permutation hypotheses.

## Build checks

The default `lake build` includes the `Checks` target.

- [AxiomsCheck.lean](AxiomsCheck.lean) checks the two headline theorems and every
  declaration in the imported `Equivalence` modules and `Generated`, including helpers
  outside the final proof. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
- [StatementsCheck.lean](StatementsCheck.lean) checks the types of the two theorems
  against explicit array sizes, return values and the hash contract. It also checks
  the byte conversion and the concrete oracle used to run the specification.

The connection to Rust relies on rustc, Charon, Aeneas and its standard library models.
The theorem applies to the extracted verifier with default features disabled. It does not
cover signing, key generation, other feature configurations, compiled machine code, timing,
or side channels. Functional equivalence alone does not transfer the upstream security theorem.

## Build record

[`BUILT`](BUILT) records the Lean toolchain, the leanSPHINCS and Aeneas commits
from [Lake's manifest](lake-manifest.json) and the Charon commit pinned by Aeneas.
Its SHA-256 digest covers the paths and contents of the library, generated model,
checks, extraction script, Lean toolchain file, Lake configuration and manifest.
It excludes downloaded packages, build artifacts and scratch files at the package root.

[`scripts/built.py`](scripts/built.py) derives the record from those inputs. Keep the
dependency pins in Lake and the extractor. To update them, change the pins, refresh
the Lake manifest with `lake update` in `formal/`, then follow the update steps below.
The record detects stale inputs. CI still regenerates the Rust model and runs Lean.

## Continuous integration

The [CI workflow](../.github/workflows/ci.yml) runs two checks on every push and pull request.

1. **Aeneas verifier model** regenerates the verifier from Rust and compares it byte for
   byte with `formal/Generated.lean`. A mismatch fails the job and prints the diff.
2. **Lean verifier equivalence** runs after the model matches. It rebuilds the model
   and proofs, runs both checks and compares `BUILT` with the current inputs.
   Only Lake dependencies are cached, keyed by
   the Lean toolchain, package configuration and manifest.

Updating the generated file can fix a stale model. A change in verifier behavior
must also satisfy the theorem. Changes outside the extracted code may leave the
model unchanged.

## Reproduce

With Git, Elan and Python 3 installed, check the committed translation from the repository root.
The first build fetches dependencies. Getting the Mathlib cache saves substantial build time.

```sh
(cd formal && lake exe cache get && lake build && python3 scripts/built.py)
```

To also check that the translation matches the Rust source, unpack the
[Aeneas nightly release](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.12.12-b89ab1e)
for your platform and put the directory containing both `aeneas` and `charon` on `PATH`.
Keep the archive's directory structure intact. Charon uses rustup to provision its matching
Rust nightly on first use. From the repository root run

```sh
make proof
```

## Updating the model or proofs

From the repository root, run `make proof-update` to regenerate `Generated.lean` and
build the proofs. The target refreshes `BUILT` only after Lean succeeds. If the build
fails, fix the proofs and rerun the target. Review both generated files and run
`make proof` before committing.

Source line numbers are part of the generated file.
The extraction starts at the verifier module and omits the unrelated derived Rust
`Hash` trait implementation for `VerifyingKey`. The verifier iterates over the three layers
and can reject at each one. The proof checks those iterations against the three
explicit calls to `Spec.verifyLayer` in the upstream specification.

The pinned Aeneas version models `chunks_exact` and `enumerate`. The
[chunk proofs](Equivalence/Proof/Verifier/Chunks.lean) relate each iteration to
the corresponding bytes in the input. WOTS, FORS and Merkle paths all have
lengths divisible by the chunk size, so the iterator drops no trailing bytes.

The verifier's local `try_some!` macro expands to a match because Aeneas lacks
a model for `?` on `Option`. The generic Keccak helpers keep nested references
out of the translated loops while preserving the `&[&[u8]]` interface.
