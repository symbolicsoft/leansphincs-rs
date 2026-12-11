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
# Specification: WOTS+C Nibble Extraction & Target-Sum Filter (`units/wots_digits`)

Formal contracts for:
- `verify::unpack_digits`: extracts all `V = 36` 4-bit digits (`< 16`) matching `Spec.digits`.
- `verify::digits_sum`: computes their exact sum (`≤ 540`) without overflow.
- `verify::digits_from_hash`: returns `Some (specDigits h)` iff `specDigitsSum h = T = 340`, else `None`.
-/

namespace Spec

open Trusted.MirAst Trusted.MirSemantics Spec.Model

/-- `verify::unpack_digits` extracts all `V = 36` WOTS+C digits (each `< W = 16`),
matching `Spec.Model.specDigits` (big-endian `toNat h / 2^(144 - 4*(i+1)) % 16`). -/
noncomputable def unpackDigitsContract (p : Program) : Prop :=
  hasBody p "rust-path-v1::verify::unpack_digits" fun defId body =>
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ (hPtr : PtrVal) (h : List UInt8),
        q.args = [.ptr hPtr] ∧
        readByteArray q.callerMem N hPtr = some h ∧
        h.length = N ∧
        (∀ i, i < V → listGetD (specDigits h) i 0 < W) ∧
        returnsExact p defId q
          ⟨usizesVal (specDigits h), q.callerMem⟩

/-- `verify::digits_sum` computes the exact sum of the 36 WOTS+C digits (`≤ 540`),
terminating without overflow or panic. -/
noncomputable def digitsSumContract (p : Program) : Prop :=
  hasBody p "rust-path-v1::verify::digits_sum" fun defId body =>
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ (hPtr : PtrVal) (h : List UInt8),
        q.args = [.ptr hPtr] ∧
        readByteArray q.callerMem N hPtr = some h ∧
        h.length = N ∧
        specDigitsSum h ≤ V * (W - 1) ∧
        returnsExact p defId q
          ⟨usizeVal (specDigitsSum h), q.callerMem⟩

/-- `verify::digits_from_hash` enforces the WOTS+C target sum `T = 340`:
returns `Some (specDigits h)` iff `specDigitsSum h == T`, otherwise `None`. -/
noncomputable def digitsFromHashContract (p : Program) : Prop :=
  hasBody p "rust-path-v1::verify::digits_from_hash" fun defId body =>
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ (hPtr : PtrVal) (h : List UInt8),
        q.args = [.ptr hPtr] ∧
        readByteArray q.callerMem N hPtr = some h ∧
        h.length = N ∧
        returnsExact p defId q
          ⟨match specDigitsFromHash h with
            | some ds => .adtVal 1 (.tuple [usizesVal ds])
            | none => .adtVal 0 (.tuple []),
           q.callerMem⟩

def specs : SpecsV2 :=
  { safety := fun _ _ => True
    property := fun p =>
      unpackDigitsContract p ∧
      digitsSumContract p ∧
      digitsFromHashContract p }

end Spec

end
