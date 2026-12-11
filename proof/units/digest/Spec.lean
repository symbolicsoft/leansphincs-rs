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
# Specification: `H_msg` Digest Bit Unpacking (`units/digest`)

Formal contract for `verify::digest_fields`, matching `Spec.digest` in
`ethereum/lean-sphincs` (`formal/Scheme/Spec.lean`):
- unpacks the 28-bit hypertree index from bytes `20..24` (`index < 2^28`);
- unpacks all `K = 16` 10-bit FORS leaf indices from bytes `0..20` (each `< 2^10 = 1024`);
- terminates without panic or UB and leaves caller memory untouched.
-/

namespace Spec

open Trusted.MirAst Trusted.MirSemantics Spec.Model

noncomputable def digestFieldsContract (p : Program) : Prop :=
  hasBody p "rust-path-v1::verify::digest_fields" fun defId body =>
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ (dPtr : PtrVal) (d : List UInt8),
        q.args = [.ptr dPtr] ∧
        readByteArray q.callerMem 24 dPtr = some d ∧
        let idx := specDigestIndex d
        let indices := specDigestForsIndices d
        idx < Nat.pow 2 28 ∧
        (∀ c, c < K → listGetD indices c 0 < Nat.pow 2 A) ∧
        returnsExact p defId q
          ⟨.tuple [usizeVal idx, usizesVal indices], q.callerMem⟩

def specs : SpecsV2 :=
  { safety := fun _ _ => True
    property := digestFieldsContract }

end Spec

end