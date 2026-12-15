import Equivalence.Proof.Keccak.Chi
import Equivalence.Proof.Keccak.Theta

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

open leanSphincs.Model leanSphincs.Keccak leansphincs.keccak

def pick (s : Lanes) (i : Usize) := s.val[i.val]?.getD 0#u64

theorem pick_set (s : Lanes) (i j : Usize) (x : U64) (h : j.val < 25) :
    pick (s.set i x) j = if i.val = j.val then x else pick s j := by
  simp [pick,h,List.getElem_set]

theorem pick_ne (s : Lanes) (i j : Usize) (x : U64) (h : j.val < 25) (hne : i.val ≠ j.val) :
    pick (s.set i x) j = pick s j := by rw [pick_set _ _ _ _ h,ite_eq_right hne]

theorem pick_same (s : Lanes) (i : Usize) (x : U64) (h : i.val < 25) :
    pick (s.set i x) i = x := by rw [pick_set _ _ _ _ h,ite_eq_left rfl]

theorem idx (s : Lanes) (i : Usize) (h : i.val < 25) :
    s.index_usize i = ok (pick s i) := by
  unfold Array.index_usize
  simp [pick,h]

theorem update (s : Lanes) (i : Usize) (x : U64) (h : i.val < 25) :
    s.update i x = ok (s.set i x) := by
  unfold Array.update
  simp [h]
  rfl

theorem wrot (x : U64) (n : U32) (hn : 0 < n.val) (hu : n.val < 64) :
    word (core.num.U64.rotate_left x n) = rot (word x) n.val := by
  apply UInt64.toBitVec_inj.mp
  change (x.bv : BitVec 64).rotateLeft n.val = _
  rw [BitVec.rotateLeft_def, rot, ite_eq_right (by omega)]
  simp [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt (show 64 - n.val < 64 by omega)]

set_option maxRecDepth 8000
theorem wpick (s : Lanes) (i : Usize) (hi : i.val < 25) :
    word (pick s i) = lane (state s) i.val := by
  rw [state_lane _ _ hi]
  simp [pick,hi]

theorem wxor (x y : U64) : word (x ^^^ y) = word x ^^^ word y := rfl

abbrev rcIter (i : Nat) : core.slice.iter.Iter U64 := ⟨RC.to_slice, i⟩

/-- Remaining obligations after the linear stage of a round. -/
def Rest (s : Lanes) (i : Nat) (hi : i < 24)
    (p : ControlFlow (core.slice.iter.Iter U64 × Lanes) Lanes → Prop) : Prop :=
    ∀ (a : Lanes) (rc : U64), rc = (RC.val[i]'(by simpa)) →
      state a = linear (state s) →
      (do
        let t ← keccak_f_loop0_loop0 ⟨rowOffsets,0⟩ a
        ok (ControlFlow.cont (rcIter (i+1), t.set 0#usize (pick t 0#usize ^^^ rc)))) ⦃ x => p x ⦄

theorem linear_step (s : Lanes) (i : Nat) (hi : i < 24)
    (p : ControlFlow (core.slice.iter.Iter U64 × Lanes) Lanes → Prop)
    (finish : Rest s i hi p) :
    keccak_f_loop0.body (rcIter i) s ⦃ x => p x ⦄ := by
  unfold keccak_f_loop0.body
  have h : (rcIter i).i < (rcIter i).slice.len := by simpa [rcIter, Slice.length] using hi
  simp only [core.slice.iter.IteratorSliceIter.next, dite_eq_left h, bind_ok,
    SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  -- Normalize straight-line array accesses before reducing the monadic binds.
  simp (config := {maxSteps := 500000}) (disch := decide +kernel) only [idx,update,lift]
  simp (config := {maxSteps := 500000}) only [↓ bind_ok]
  unfold Rest at finish
  have he := Slice.getElem_Nat_eq RC.to_slice i (by simpa using hi)
  simp only [Array.val_to_slice] at he
  refine finish _ _ he ?_
  simp (config := {maxSteps := 1000000}) (disch := decide +kernel) only [↓ pick_same,↓ pick_ne]
  apply linear_ext
  intro i hi
  have hp : keccakPi i < 25 := by unfold keccakPi; omega
  simp (config := {maxSteps := 1000000, contextual := false}) only [lane_set _ _ _ _ hp]
  -- Select the last write to each destination before expanding the word operations.
  interval_cases i <;>
    simp (config := {maxSteps := 500000}) (disch := decide +kernel) only [↓ ite_eq_left,↓ ite_eq_right] <;>
    simp (disch := decide +kernel) [wxor,wrot,wpick,theta,col,keccakRho,UInt64.xor_assoc]
  rfl

end Equivalence
