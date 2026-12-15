import Equivalence.Proof.Keccak.Chi

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

open leanSphincs.Model leanSphincs.Keccak leansphincs.keccak

theorem constants : RC.val.map word = keccakRC := by decide +kernel

theorem iota (s : Lanes) (rc : U64) (a : KeccakState)
    (hs : state s = chi (linear a)) :
    state (s.set 0#usize (s.val[0]'(by simp) ^^^ rc)) = round a (word rc) := by
  change _ = (chi (linear a)).setIfInBounds 0 (lane (chi (linear a)) 0 ^^^ word rc)
  rw [← hs]
  apply lanes_ext
  intro j hj
  rw [lane_set _ _ _ _ hj]
  have get (b : KeccakState) (i : Nat) (hi : i < 25) : lane b i = b[i] := by
    simp [lane, Array.getD,hi]
  have hx (x y : U64) : word (x ^^^ y) = word x ^^^ word y := rfl
  rw [get _ j hj,get _ j hj,Vector.getElem_setIfInBounds, hx, state_lane _ 0 (by decide)]
  simp

end Equivalence
