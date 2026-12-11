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
# Specification: Public Key Serialization & Hash Primitives (`units/keys`)

Formal contracts for:
- `verify::VerifyingKey::from_bytes`: 36-byte public key decoding (`Spec.verify`).
- `verify::VerifyingKey::to_bytes`: 36-byte public key encoding (inverse of `from_bytes`).
- `verify::concat_hashes`: 18+18 -> 36-byte concatenation (`left ‖ right`).
- `verify::hashes_eq`: exact 18-byte equality (sound & complete, branchless).
- `verify::read_hash`: bounds-safe 18-byte slice read (returns `[0; 18]` if out of bounds).
- `verify::write_hash`: bounds-safe 18-byte slice write with strict memory framing (`untouchedOutside`).
-/

namespace Spec

open Trusted.MirAst Trusted.MirSemantics Spec.Model

/-- `VerifyingKey::from_bytes` splits a 36-byte public key into `(P, root) = (pk[0..18], pk[18..36])`. -/
noncomputable def fromBytesContract (p : Program) : Prop :=
  hasBody p "rust-path-v1::verify::VerifyingKey::from_bytes" fun defId body =>
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ (pkPtr : PtrVal) (pk : List UInt8),
        q.args = [.ptr pkPtr] ∧
        readByteArray q.callerMem 36 pkPtr = some pk ∧
        let (pubSeed, root) := specFromBytes pk
        returnsExact p defId q
          ⟨.tuple [bytesVal pubSeed, bytesVal root], q.callerMem⟩

/-- `VerifyingKey::to_bytes` encodes `VerifyingKey { p, root }` back into `p ‖ root` (36 bytes). -/
noncomputable def toBytesContract (p : Program) : Prop :=
  hasBody p "rust-path-v1::verify::VerifyingKey::to_bytes" fun defId body =>
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ (vkPtr : PtrVal) (pubSeed root : List UInt8),
        q.args = [.ptr vkPtr] ∧
        (∃ lay,
          loadPtr q.callerMem
            (.struct_ lay [.array (.int .i8 false) 18, .array (.int .i8 false) 18]) vkPtr =
            some (.tuple [bytesVal pubSeed, bytesVal root])) ∧
        pubSeed.length = N ∧ root.length = N ∧
        returnsExact p defId q
          ⟨bytesVal (specToBytes pubSeed root), q.callerMem⟩

/-- `verify::concat_hashes` returns `left ‖ right` for all 18-byte hashes. -/
noncomputable def concatHashesContract (p : Program) : Prop :=
  hasBody p "rust-path-v1::verify::concat_hashes" fun defId body =>
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ (left right : List UInt8),
        q.args = [bytesVal left, bytesVal right] ∧
        left.length = N ∧ right.length = N ∧
        returnsExact p defId q
          ⟨bytesVal (left ++ right), q.callerMem⟩

/-- `verify::hashes_eq` returns `true` iff `a = b` byte-for-byte. -/
noncomputable def hashesEqContract (p : Program) : Prop :=
  hasBody p "rust-path-v1::verify::hashes_eq" fun defId body =>
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ (a b : List UInt8),
        q.args = [bytesVal a, bytesVal b] ∧
        a.length = N ∧ b.length = N ∧
        returnsExact p defId q
          ⟨.bool (bytesEq a b), q.callerMem⟩

/-- `verify::read_hash` never panics for any slice length or `offset : usize`:
returns `bytes[offset .. offset + 18]` when in bounds, `[0; 18]` otherwise. -/
noncomputable def readHashContract (p : Program) : Prop :=
  hasBody p "rust-path-v1::verify::read_hash" fun defId body =>
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ (ptr : PtrVal) (len : UInt64) (off : ScalarVal) (bs : List UInt8),
        q.args = [.slicePtr ptr len, .scalar off] ∧
        readByteSlice q.callerMem ptr len.toNat = some bs ∧
        returnsExact p defId q
          ⟨bytesVal (specReadHash bs off.bits.toNat), q.callerMem⟩

/-- `verify::write_hash` never panics for any slice length or `offset : usize`:
writes `h` into `dst[offset .. offset + 18]` when in bounds, leaves `dst`
unchanged otherwise, and leaves all memory outside the written slice untouched. -/
noncomputable def writeHashContract (p : Program) : Prop :=
  hasBody p "rust-path-v1::verify::write_hash" fun defId body =>
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ (dstPtr hPtr : PtrVal) (len : UInt64) (off : ScalarVal)
        (dst0 h : List UInt8) (cm1 : CallerMemory),
        q.args = [.slicePtr dstPtr len, .scalar off, .ptr hPtr] ∧
        readByteSlice q.callerMem dstPtr len.toNat = some dst0 ∧
        readByteArray q.callerMem N hPtr = some h ∧
        returnsExact p defId q ⟨.unit, cm1⟩ ∧
        readByteSlice cm1 dstPtr len.toNat = some (specWriteHash dst0 off.bits.toNat h) ∧
        (∀ aid, dstPtr.allocId = some aid →
          untouchedOutside q.callerMem cm1 aid
            dstPtr.offsetBytes.toNat (dstPtr.offsetBytes.toNat + len.toNat))

def specs : SpecsV2 :=
  { safety := fun _ _ => True
    property := fun p =>
      fromBytesContract p ∧
      toBytesContract p ∧
      concatHashesContract p ∧
      hashesEqContract p ∧
      readHashContract p ∧
      writeHashContract p }

end Spec

end