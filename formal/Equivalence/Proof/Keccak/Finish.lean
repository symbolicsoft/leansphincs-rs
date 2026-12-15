import Equivalence.Proof.Keccak.State

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

open leanSphincs.Model leanSphincs.Keccak leansphincs.keccak


/-- The suffix and final bit are written into the zero-filled tail of the block. -/
theorem tailZero (b : Block) (n : Usize) (xs : Spec.Bytes) (hl : xs.length = n.val)
    (hb : bytes b.val = xs ++ List.replicate (136-n.val) 0)
    (i : Usize) (lo : n.val ≤ i.val) (hi : i.val < 136) :
    b.val[i.val]'(by simpa using hi) = 0#u8 := by
  have hz := congrArg (fun ys => ys[i.val]?) hb
  rw [List.getElem?_append_right (by omega),List.getElem?_replicate] at hz
  have h : i.val - xs.length < 136 - n.val := by omega
  apply (byte_inj _ _).mp
  simpa [h, bytes, hi] using hz

theorem pad (b : Block) (n : Usize) (xs : Spec.Bytes) (hn : n.val < 136)
    (hl : xs.length = n.val) (hb : bytes b.val = xs ++ List.replicate (136-n.val) 0)
    (a1 : Block) (ha : a1 = b.set n 1#u8)
    (i : Usize) (hi : i.val = 136 - 1) (v : U8) (hv : v = a1.val[i.val]'(by simp [hi]))
    (x : U8) (hx : x.val = (v ^^^ 128#u8).val) :
    bytes (a1.set i x).val = padBlock padFirst xs := by
  have hfirst : bytes a1.val =
      ((xs ++ List.replicate (136-n.val) 0).modify n.val (· ^^^ padFirst)) := by
    have hz : (xs ++ List.replicate (136-n.val) 0)[n.val]? = some 0 := by
      rw [List.getElem?_append_right hl.le,hl,Nat.sub_self, List.getElem?_replicate]
      simp [hn]
    rw [ha, Array.set_val_eq, bytes,List.map_set, ← bytes,hb,List.modify_eq_set,hz]
    rfl
  rw [padBlock,rate,hl,← hfirst, Array.set_val_eq, bytes,List.map_set,
    ← bytes, List.modify_eq_set, ← hi, List.getElem?_eq_getElem (by simp [bytes,hi])]
  congr 2
  simp [bytes, hx, hv]
  rfl

theorem squeezeOnce (hp : PermutationCorrect) (hq : SqueezeCorrect) (s : Lanes)
    (out : Slice U8) (h : out.length ≤ 32) :
    sponge_loop1 (fun x => x) out s ⦃ r back =>
      bytes (back r).val = (output (keccakF1600 (state s))).take out.length ∧
      (back r).length = out.length ⦄ := by
  unfold PermutationCorrect at hp
  unfold SqueezeCorrect at hq
  unfold sponge_loop1 loop
  simp only [sponge_loop1.body, RATE]
  step
  split
  · step*
    simp_all [bytes,Slice.length]
  · step*
    obtain ⟨⟨u,v⟩,back⟩ := x
    simp only at *
    step*
    unfold loop
    step
    split
    · step*
      have hle : out.val.length ≤ 136 := by scalar_tac
      simp_all [bytes,Slice.length]
    · scalar_tac

end Equivalence
