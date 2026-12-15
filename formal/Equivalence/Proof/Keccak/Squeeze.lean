import Equivalence.Proof.Keccak.State

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

open leanSphincs.Model leanSphincs.Keccak leansphincs.keccak


theorem word_le (x : U64) : bytes (x.bv.toLEBytes.map UScalar.mk) = wordBytes (word x) := by
  simp only [BitVec.toLEBytes, Nat.reduceSub, Nat.reduceGT, ↓reduceIte]
  simp [bytes,wordBytes,List.range_succ]
  have h (b : BitVec 8) : UInt8.ofNat (UScalar.mk b : U8).val = UInt8.ofBitVec b := by
    simp [show (UScalar.mk b : U8).val = b.toNat from rfl]
  simp only [h, ← UInt8.toBitVec_inj, UInt64.toBitVec_toUInt8,
    UInt64.toBitVec_shiftRight, word]
  repeat' apply And.intro
  all_goals try trivial
  all_goals
    apply BitVec.eq_of_getElem_eq
    intro j hj
    simp (disch := omega) [BitVec.getElem_setWidth, ← Nat.add_assoc]

theorem next_word (st : Lanes) (i n : Nat) (hi : i < 4) (hn : n ≤ 8) :
    (output (state st)).take (i*8+n) = (output (state st)).take (i*8) ++
      (wordBytes (word (st.val[i]'(by simp; omega)))).take n := by
  rw [List.take_add]
  congr 1
  conv => lhs; rw [← Nat.min_eq_left hn, ← List.take_take]
  rw [ ← state_lane st i (by omega)]
  interval_cases i <;> simp [output,digestBytes,wordBytes,List.range_succ]

theorem copy_prefix (u : Slice U8) (v : List U8) (i n : Nat)
    (hv : v.length = n) (h : i + n ≤ u.length) :
    bytes ((u.val.setSlice! i v).take (i+n)) = bytes (u.val.take i) ++ bytes v := by
  change i + n ≤ u.val.length at h
  have hl : (u.val.take i ++ v).length = i + n := by
    simp [hv,Nat.min_eq_left (show i ≤ u.val.length by omega)]
  rw [List.setSlice!,Nat.min_eq_left (by omega),List.take_length,
      List.take_append_of_le_length (by omega),List.take_of_length_le hl.le]
  simp [bytes]

theorem squeeze : SqueezeCorrect := by
  intro st out h
  unfold squeeze_block
  have hloop : squeeze_block_loop st out 0#usize ⦃ (buf,i) =>
      buf.length = out.length ∧ i.val = out.length / 8 ∧
      bytes (buf.val.take (i.val*8)) = (output (state st)).take (i.val*8) ⦄ := by
    unfold squeeze_block_loop
    apply loop.spec_decr_nat (fun (_,i) => out.length / 8 - i.val)
      (fun (buf,i) => buf.length = out.length ∧ i.val ≤ out.length / 8 ∧
        bytes (buf.val.take (i.val*8)) = (output (state st)).take (i.val*8))
    · rintro ⟨buf,i⟩ he
      simp only [squeeze_block_loop.body] at *
      obtain ⟨hl,hi,hb⟩ := he
      step*
      rw [s_post2,Slice.setSlice!_length, i3_post, i6_post, Nat.add_mul,Nat.one_mul]
      refine ⟨hl, by scalar_tac, ?_, by scalar_tac⟩
      rw [s2_post,s1_post]
      rw [Slice.setSlice!_val]
      simp only [Array.val_to_slice]
      rw [copy_prefix buf a.val (i.val*8) 8 (by simp) (by scalar_tac),hb,a_post,word_le,i5_post,
        next_word _ _ _ (by scalar_tac) (by decide),List.take_of_length_le (l := wordBytes _) (by simp [wordBytes])]
    · simp [bytes]
  step*
  · scalar_tac
  · have he : i.val*8 + rem.val = out.length := by scalar_tac
    have hb : out1.val.length = out.length := out1_post
    refine ⟨?_,by simp [Slice.length,s_post2,hb]⟩
    rw [s_post2,i2_post, ← List.take_of_length_le (l := List.setSlice! ..)
      (show (out1.val.setSlice! (i.val*8) s2.val).length ≤ i.val*8+rem.val by simp [hb,he]),
      copy_prefix _ _ _ _ (by rw [s2_post];exact s1_post1) (by omega),out1_post2,s2_post,s1_post,
      ← he,next_word _ _ _ (by scalar_tac) (by scalar_tac)]
    have hw := word_le i3
    simp [bytes] at hw
    simp [List.slice,bytes,a_post,← i3_post,hw]
  · have he : i.val*8 = out.length := by scalar_tac
    rw [he,List.take_of_length_le (show out1.val.length ≤ out.length from out1_post.le)] at out1_post2
    exact ⟨out1_post2,out1_post⟩

end Equivalence
