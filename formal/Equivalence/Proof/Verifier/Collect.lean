import Equivalence.Proof.Verifier.Composition
import Equivalence.Proof.Verifier.Climb

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

theorem run_mapM {α β : Type} (xs : List α) (f : α → Spec.Perm β) :
    run (xs.mapM f) = xs.map (fun x => run (f x)) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.mapM_cons, ih]

def Collected (results : List Spec.Bytes) (buf : List U8) (i : Nat) :=
  bytes (buf.take (i * 20)) = (results.take i).flatten

theorem collect_next (rs : List Spec.Bytes) (buf : List U8) (i : Nat) (v : Hash)
    (hi : i < rs.length) (hb : i*20 + 20 ≤ buf.length)
    (h : Collected rs buf i) (hv : bytes v.val = rs[i]) :
    Collected rs (buf.setSlice! (i * 20) v.val) (i+1) := by
  have ht : (buf.take (i*20) ++ v.val).length = i * 20 + 20 := by
    simp [Nat.min_eq_left (show i*20 ≤ buf.length by omega)]
  have he : ((buf.take (i*20) ++ v.val) ++ buf.drop (i*20+20)).take (i*20+20) =
      buf.take (i*20) ++ v.val := by
    exact ht ▸ List.take_left (l₁ := buf.take (i*20) ++ v.val) (l₂ := buf.drop (i*20+20))
  unfold Collected at *
  rw [← List.take_append_getElem hi, List.flatten_append, List.flatten_singleton, ← hv, ← h]
  have hmin : min v.val.length (buf.length - i*20) = v.val.length := by simp; omega
  rw [List.setSlice!, hmin, List.take_length, show v.val.length = 20 by simp, Nat.succ_mul, he]
  simp [bytes]

theorem collect_done (rs : List Spec.Bytes) (buf : List U8) (i : Nat)
    (h : Collected rs buf i) (hi : rs.length ≤ i) (hb : buf.length ≤ i*20) :
    bytes buf = rs.flatten := by
  unfold Collected at h
  rwa [List.take_of_length_le hb, List.take_of_length_le hi] at h

end Equivalence
