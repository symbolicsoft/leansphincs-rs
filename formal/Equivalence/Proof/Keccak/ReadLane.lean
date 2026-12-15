import Equivalence.Proof.Keccak.State

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 800000

open leanSphincs.Model leanSphincs.Keccak leansphincs.keccak


def bit (x : UInt64) (k : Nat) := x.toBitVec.getLsbD k

theorem bit_or (x y : UInt64) (k : Nat) :
    bit (x ||| y) k = (bit x k || bit y k) := by simp [bit]

theorem bit_byte (x : U8) (k j : Nat) (hj : j < 8) :
    bit (x.val.toUInt8.toUInt64 <<< (8*j).toUInt64) k =
      (decide (k / 8 = j) && Byte.testBit x.bv (k % 8)) := by
  have hb : x.val.toUInt8 = UInt8.ofBitVec x.bv := by
    apply UInt8.toNat_inj.mp
    simp [Nat.toUInt8]
  rw [hb]
  simp [bit,Byte.testBit, Nat.mod_eq_of_lt (show 8*j < 64 by omega)]

  by_cases h : k/8 = j
  · simp [show k - 8*j = k%8 by omega,h, show k < 64 by omega, show ¬ k < 8*j by omega,
      show k%8 < 64 by omega]
    rfl
  · have hz : k < 8*j ∨ 8 ≤ k - 8*j := by omega
    rcases hz with hz|hz
    · simp [hz,h]
    · rw [BitVec.getLsbD_of_ge _ _ hz]
      simp [h]

theorem read_lane (b : Block) (i : Nat) (hi : i < 17)
    (v : List U8) (hv : v = (b.val.drop (i*8)).take 8) (h : 8*(v.map U8.bv).length = 64) :
    UInt64.ofBitVec ((BitVec.fromLEBytes (v.map U8.bv)).cast h) = littleEndianLane (bytes b.val) i := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getElem_eq
  intro k hk
  rw [UInt64.toBitVec_ofBitVec,BitVec.getElem_cast,BitVec.fromLEBytes_getElem,List.getElem_map]
  simp only [hv, List.getElem_take,List.getElem_drop]
  simp only [littleEndianLane,List.range_succ,List.range_zero,List.foldl_append,List.foldl_cons,List.foldl_nil]

  have read (j : Nat) (hj : j < 8) :
      (bytes b.val).getD (8*i+j) 0 = (b.val[i*8+j]'(by simp; omega)).val.toUInt8 := by
    rw [Nat.mul_comm 8,List.getD,List.getElem?_eq_getElem (by simp [bytes]; omega)]
    simp [bytes]
  change _ = bit _ k
  simp (disch := decide) only [bit_or,read,bit_byte]

  have hz : bit 0 k = false := by simp [bit]
  have hu : k / 8 < 8 := by omega
  rcases show k/8 = 0 ∨ k/8 = 1 ∨ k/8 = 2 ∨ k/8 = 3 ∨ k/8 = 4 ∨ k/8 = 5 ∨ k/8 = 6 ∨ k/8 = 7 by omega with
    e|e|e|e|e|e|e|e <;> simp [e,hz]

end Equivalence
