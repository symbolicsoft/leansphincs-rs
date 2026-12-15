import Equivalence.Proof.Keccak.State

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

open leanSphincs.Model leanSphincs.Keccak leansphincs.keccak


theorem lanes_ext (s t : KeccakState) (h : ∀ i : Nat, i < 25 → lane s i = lane t i) : s = t := by
  ext i hi : 1
  simpa [lane,Array.getD,hi] using h i hi

theorem lane_set (s : Lanes) (i : Usize) (x : U64) (j : Nat) (hj : j < 25) :
    lane (state (s.set i x)) j = if i.val = j then word x else lane (state s) j := by
  simp only [state_lane _ j hj,Array.set_val_eq,List.getElem_set]
  split <;> rfl

theorem lane_mix (s : KeccakState) (b : Spec.Bytes) (j : Nat) (hj : j < 25) :
    lane (mix s b) j = if j < 17 then lane s j ^^^ littleEndianLane b j else lane s j := by
  simp [mix,lane,Array.getD,hj]

end Equivalence
