import Equivalence.Proof.Keccak.Linear
import Equivalence.Proof.Keccak.Iota

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

open leanSphincs.Model leanSphincs.Keccak leansphincs.keccak

set_option maxRecDepth 8000

theorem permutation : PermutationCorrect := by
  intro st
  unfold keccak_f SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  simp only [bind_ok, keccak_f_loop0]
  apply loop.spec_decr_nat (fun (it,_) => 24 - it.i)
    (fun (it,s) => it.slice = RC.to_slice ∧ it.i ≤ 24 ∧
      (keccakRC.drop it.i).foldl round (state s) = keccakF1600 (state st))
  · rintro ⟨⟨v,i⟩,s⟩ h
    simp only at *
    obtain ⟨rfl,hr,he⟩ := h
    by_cases hlt : i < 24
    · apply linear_step _ _ hlt
      intro a rc hrc ha
      step with rows
      refine ⟨by omega,?_,by omega⟩
      have hconst : word rc = keccakRC[i]'(by exact hlt) := by
        simp only [← constants,List.getElem_map,hrc]
      have ht : state t = chi (linear (state s)) := by rw [t_post,ha]
      have hz : pick t 0#usize = t.val[0]'(by simp) := by simp [pick]
      rw [List.drop_eq_getElem_cons (show i < keccakRC.length from hlt),List.foldl_cons] at he
      rw [hz,iota _ _ _ ht,hconst]
      exact he
    · obtain rfl : i = 24 := by omega
      rw [List.drop_of_length_le (by decide),List.foldl_nil] at he
      unfold keccak_f_loop0.body
      have h : ¬24 < RC.to_slice.len.val := by decide +kernel
      simp only [core.slice.iter.IteratorSliceIter.next, dite_eq_right h, bind_ok]
      step*
  · simp [keccakF1600, Array.to_slice]

end Equivalence
