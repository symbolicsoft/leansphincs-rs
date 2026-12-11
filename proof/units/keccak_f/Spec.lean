module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Trusted.MirSemantics
public import Spec.Model

@[expose] public section

/-!
# Specification: Keccak-f[1600] Permutation (`units/keccak_f`)

Formal contracts for the entire Keccak-f[1600] permutation, matching
`ethereum/lean-sphincs` (`formal/Scheme/Keccak.lean`):
- `keccak::keccak_rc`: all 24 round constants (`Keccak.keccakRC`).
- `keccak::keccak_theta`: θ column-parity diffusion step (`Keccak.linear`, part 1).
- `keccak::keccak_rho_pi`: ρ bit-rotations and π lane permutation (`Keccak.keccakRho`, `Keccak.keccakPi`).
- `keccak::keccak_chi_iota`: χ nonlinear row mixing and ι round-constant XOR (`Keccak.round`).
- `keccak::keccak_round`: single Keccak-f[1600] round (`χ ∘ ι ∘ π ∘ ρ ∘ θ`).
- `keccak::keccak_f`: full 24-round in-place permutation (`Keccak.keccakF1600`) with memory framing.
-/

namespace Spec

open Trusted.MirAst Trusted.MirSemantics Spec.Model

/-- `keccak::keccak_rc` returns the exact `Keccak.keccakRC` constant for every `round : usize`. -/
noncomputable def keccakRcContract (p : Program) : Prop :=
  hasBody p "rust-path-v1::keccak::keccak_rc" fun defId body =>
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ round : ScalarVal,
        q.args = [.scalar round] ∧
        returnsExact p defId q
          ⟨u64Val (listGetD specKeccakRC round.bits.toNat 0), q.callerMem⟩

/-- `keccak::keccak_theta` equals `Spec.Model.specKeccakTheta` on all 25-lane states. -/
noncomputable def keccakThetaContract (p : Program) : Prop :=
  hasBody p "rust-path-v1::keccak::keccak_theta" fun defId body =>
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ s : List UInt64,
        q.args = [stateVal s] ∧
        s.length = 25 ∧
        returnsExact p defId q
          ⟨stateVal (specKeccakTheta s), q.callerMem⟩

/-- `keccak::keccak_rho_pi` equals `Spec.Model.specKeccakRhoPi` (matching `keccakPi` and `keccakRho`). -/
noncomputable def keccakRhoPiContract (p : Program) : Prop :=
  hasBody p "rust-path-v1::keccak::keccak_rho_pi" fun defId body =>
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ s : List UInt64,
        q.args = [stateVal s] ∧
        s.length = 25 ∧
        returnsExact p defId q
          ⟨stateVal (specKeccakRhoPi s), q.callerMem⟩

/-- `keccak::keccak_chi_iota` equals `Spec.Model.specKeccakChiIota`. -/
noncomputable def keccakChiIotaContract (p : Program) : Prop :=
  hasBody p "rust-path-v1::keccak::keccak_chi_iota" fun defId body =>
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ (b : List UInt64) (rc : UInt64),
        q.args = [stateVal b, u64Val rc] ∧
        b.length = 25 ∧
        returnsExact p defId q
          ⟨stateVal (specKeccakChiIota b rc), q.callerMem⟩

/-- `keccak::keccak_round` equals `Spec.Model.specKeccakRound`. -/
noncomputable def keccakRoundContract (p : Program) : Prop :=
  hasBody p "rust-path-v1::keccak::keccak_round" fun defId body =>
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ (s : List UInt64) (rc : UInt64),
        q.args = [stateVal s, u64Val rc] ∧
        s.length = 25 ∧
        returnsExact p defId q
          ⟨stateVal (specKeccakRound s rc), q.callerMem⟩

/-- `keccak::keccak_f` transforms `*state` in place by all 24 rounds of `Keccak.keccakF1600`,
terminates without panic/UB, and leaves all caller memory outside the 200-byte state untouched. -/
noncomputable def keccakFContract (p : Program) : Prop :=
  hasBody p "rust-path-v1::keccak::keccak_f" fun defId body =>
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ (sPtr : PtrVal) (s0 : List UInt64) (cm1 : CallerMemory),
        q.args = [.ptr sPtr] ∧
        readState q.callerMem sPtr = some s0 ∧
        s0.length = 25 ∧
        returnsExact p defId q ⟨.unit, cm1⟩ ∧
        readState cm1 sPtr = some (specKeccakF1600 s0) ∧
        (∀ aid, sPtr.allocId = some aid →
          untouchedOutside q.callerMem cm1 aid
            sPtr.offsetBytes.toNat (sPtr.offsetBytes.toNat + 200))

def specs : SpecsV2 :=
  { safety := fun _ _ => True
    property := fun p =>
      keccakRcContract p ∧
      keccakThetaContract p ∧
      keccakRhoPiContract p ∧
      keccakChiIotaContract p ∧
      keccakRoundContract p ∧
      keccakFContract p }

end Spec

end