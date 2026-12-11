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
# Specification: Keccak Sponge Absorption, Squeezing & Copying (`units/sponge_ops`)

Formal contracts for the bounded slice loops underlying Keccak-256 and SHAKE256,
matching `ethereum/lean-sphincs` (`formal/Scheme/Keccak.lean`, `Shake.lean`):
- `keccak::xor_block`: XORs up to `RATE_LANES = 17` little-endian `u64` lanes into `state`.
- `keccak::squeeze_block_at`: squeezes up to `RATE = 136` little-endian bytes from `state` into `out` at `offset`.
- `keccak::copy_into`: copies up to `min(src.len(), dst.len() - offset)` bytes into `dst` at `offset`.

All three contracts quantify over **arbitrary slice lengths and offsets** and prove
termination, panic-freedom, exact functional equivalence, and strict `untouchedOutside` memory framing.
-/

namespace Spec

open Trusted.MirAst Trusted.MirSemantics Spec.Model

/-- `keccak::xor_block` terminates without panic/UB for all slice lengths,
XORs little-endian lanes matching `Spec.Model.specXorBlock`, and leaves all memory
outside `state` untouched. -/
noncomputable def xorBlockContract (p : Program) : Prop :=
  hasBody p "rust-path-v1::keccak::xor_block" fun defId body =>
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ (stPtr blkPtr : PtrVal) (stLen blkLen : UInt64)
        (st0 : List UInt64) (blk : List UInt8) (cm1 : CallerMemory),
        q.args = [.slicePtr stPtr stLen, .slicePtr blkPtr blkLen] ∧
        readU64Slice q.callerMem stPtr stLen.toNat = some st0 ∧
        readByteSlice q.callerMem blkPtr blkLen.toNat = some blk ∧
        returnsExact p defId q ⟨.unit, cm1⟩ ∧
        readU64Slice cm1 stPtr stLen.toNat = some (specXorBlock st0 blk) ∧
        (∀ aid, stPtr.allocId = some aid →
          untouchedOutside q.callerMem cm1 aid
            stPtr.offsetBytes.toNat (stPtr.offsetBytes.toNat + 8 * stLen.toNat))

/-- `keccak::squeeze_block_at` terminates without panic/UB for all slice lengths
and offsets, extracts bytes matching `Spec.Model.specSqueezeBlockAt`, and leaves
all memory outside `out` untouched. -/
noncomputable def squeezeBlockAtContract (p : Program) : Prop :=
  hasBody p "rust-path-v1::keccak::squeeze_block_at" fun defId body =>
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ (stPtr outPtr : PtrVal) (stLen outLen : UInt64) (off : ScalarVal)
        (st : List UInt64) (out0 : List UInt8) (cm1 : CallerMemory),
        q.args = [.slicePtr stPtr stLen, .slicePtr outPtr outLen, .scalar off] ∧
        readU64Slice q.callerMem stPtr stLen.toNat = some st ∧
        readByteSlice q.callerMem outPtr outLen.toNat = some out0 ∧
        returnsExact p defId q ⟨.unit, cm1⟩ ∧
        readByteSlice cm1 outPtr outLen.toNat = some (specSqueezeBlockAt st out0 off.bits.toNat) ∧
        (∀ aid, outPtr.allocId = some aid →
          untouchedOutside q.callerMem cm1 aid
            outPtr.offsetBytes.toNat (outPtr.offsetBytes.toNat + outLen.toNat))

/-- `keccak::copy_into` terminates without panic/UB for all slice lengths and
offsets, copies bytes matching `Spec.Model.specCopyInto`, and leaves all memory
outside `dst` untouched. -/
noncomputable def copyIntoContract (p : Program) : Prop :=
  hasBody p "rust-path-v1::keccak::copy_into" fun defId body =>
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ (dstPtr srcPtr : PtrVal) (dstLen srcLen : UInt64) (off : ScalarVal)
        (dst0 src : List UInt8) (cm1 : CallerMemory),
        q.args = [.slicePtr dstPtr dstLen, .scalar off, .slicePtr srcPtr srcLen] ∧
        readByteSlice q.callerMem dstPtr dstLen.toNat = some dst0 ∧
        readByteSlice q.callerMem srcPtr srcLen.toNat = some src ∧
        returnsExact p defId q ⟨.unit, cm1⟩ ∧
        readByteSlice cm1 dstPtr dstLen.toNat = some (specCopyInto dst0 off.bits.toNat src) ∧
        (∀ aid, dstPtr.allocId = some aid →
          untouchedOutside q.callerMem cm1 aid
            dstPtr.offsetBytes.toNat (dstPtr.offsetBytes.toNat + dstLen.toNat))

def specs : SpecsV2 :=
  { safety := fun _ _ => True
    property := fun p =>
      xorBlockContract p ∧
      squeezeBlockAtContract p ∧
      copyIntoContract p }

end Spec

end
