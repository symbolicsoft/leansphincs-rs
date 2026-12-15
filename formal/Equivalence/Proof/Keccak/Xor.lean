import Equivalence.Proof.Keccak.ReadLane
import Equivalence.Proof.Keccak.Lane

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 500000

open leanSphincs.Model leanSphincs.Keccak leansphincs.keccak


theorem xorCorrect : XorCorrect := by
  intro st b
  unfold xor_block xor_block_loop
  apply loop.spec_decr_nat (fun (_,i) => 17 - i.val)
    (fun (a,i) => i.val ≤ 17 ∧ ∀ j : Nat, j < 25 → lane (state a) j =
      if j < i.val then lane (state st) j ^^^ littleEndianLane (bytes b.val) j else lane (state st) j)
  · rintro ⟨cur,i⟩ h
    simp only [xor_block_loop.body, RATE_LANES,RATE] at *
    obtain ⟨hi,he⟩ := h
    step*
    · refine ⟨by scalar_tac,?_,by scalar_tac⟩
      intro j hj
      rw [a_post, lane_set _ _ _ _ hj, i7_post]
      by_cases hji : j = i.val
      · subst j
        rw [ite_eq_left rfl, ite_eq_left (by omega)]
        have hw : word i4 = littleEndianLane (bytes b.val) i.val := by
          unfold word
          rw [i4_post]
          apply read_lane _ _ (by scalar_tac)
          rw [s2_post,to_slice_mut_back_post,Array.from_slice_val _ _ (show s1.length = 8 by omega)]
          simp [s1_post, List.slice,i3_post,i2_post]
        have hh := he i.val hj
        rw [ite_eq_right (by omega),state_lane cur _ hj] at hh
        rw [← hw,← hh,← i5_post]
        simp [word,i6_post1]
      · rw [ite_eq_right (by omega), he j hj]
        by_cases hlt : j < i.val
        · rw [ite_eq_left hlt,ite_eq_left (by omega)]
        · rw [ite_eq_right hlt,ite_eq_right (by omega)]
    · have hn : i.val = 17 := by scalar_tac
      apply lanes_ext
      intro j hj
      rw [he j hj,hn,lane_mix _ _ _ hj]
  · simp

end Equivalence
