import Equivalence.Proof.Verifier.Hash
import Equivalence.Proof.Verifier.Chunks
import Proof.Spec.BridgeKeygen

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

abbrev Node := Nat → Nat → Spec.Bytes → Spec.Perm Spec.Bytes
abbrev RustNode (T : Type) := core.ops.function.Fn T (Usize × Usize × Slice U8) Hash

def tailClimb (f : Node) (v : Spec.Bytes) (index : Nat) (path : Spec.Bytes) (z : Nat) :=
  run (((Spec.chunks (path.drop (z * 20)) 20).zipIdx z).foldlM (fun value (sibling, j) =>
    f (j + 1) (index / 2 ^ (j + 1))
      (if index / 2 ^ j % 2 = 0 then value ++ sibling else sibling ++ value)) v)

theorem climb {T : Type} (inst : RustNode T) (node : T) (f : Node)
    (v : Hash) (index : Usize) (path : Slice U8)
    (hlen : path.length % 20 = 0) (hmax : path.length ≤ 400)
    (hn : ∀ (z i : Usize) (x : Slice U8), z.val ≤ path.length / 20 → i.val ≤ index.val →
       inst.call node (z,i,x) ⦃ y => bytes y.val = run (f z.val i.val (bytes x.val)) ⦄) :
    verify.climb inst node v index path ⦃ y =>
      bytes y.val = run (Spec.climb f (bytes v.val) index.val (Spec.chunks (bytes path.val) Spec.N)) ⦄ := by
  let finish (x : Hash) (z : Nat) := tailClimb f (bytes x.val) index.val (bytes path.val) z
  unfold verify.climb params.N
  step with beginChunks as ⟨ce,hce⟩
  simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok,verify.climb_loop]
  apply loop.spec_decr_nat (fun (it,_) => path.length / 20 - it.count.val)
    (fun (it,x) => remaining path 20 it ∧ finish x it.count.val = finish v 0)
  · rintro ⟨it,x⟩ h
    simp only [verify.climb_loop.body, params.N] at *
    obtain ⟨hr,h⟩ := h
    have hw : 20 < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
    by_cases hz : it.count.val < path.length / 20
    · apply WP.spec_bind (chunkSome path 20 it hr (by decide) (by omega))
      rintro ⟨o,it'⟩ ⟨sib,ho,hlen',hsib,hcount,hr'⟩
      simp only at ho hcount hr'
      subst o
      step
      step
      step
      have hbit : i1 = 0#usize ↔ index.val / 2^it.count.val % 2 = 0 := by
        rw [show i1 = 0#usize ↔ i1.val = (0#usize).val from ⟨UScalar.val_eq_of_eq, UScalar.eq_of_val_eq⟩]
        simp [i1_post, i_post, Nat.shiftRight_eq_div_pow]
      have hpath : (bytes path.val).drop (it.count.val * 20) ≠ [] := by
        simp [bytes]
        change it.count.val * 20 < path.length
        omega
      unfold finish tailClimb Spec.chunks at h
      rw [Spec.toChunks_eq_cons _ (by decide) _ hpath, List.zipIdx_cons, List.foldlM_cons, run_bind] at h
      split <;> step*
      all_goals try scalar_tac
      all_goals try (rw [i2_post, Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self ..)
      all_goals
        refine ⟨hr', ?_, by omega⟩
        apply Eq.trans _ h
        simp_all [finish,tailClimb, Spec.chunks, bytes, List.setSlice!, List.slice, List.take_take,
          Nat.shiftRight_eq_div_pow, List.drop_drop, Nat.add_mul, show x.val.take 20 = x.val by
            apply List.take_of_length_le; simp]
    · apply WP.spec_bind (chunkNone path 20 it hr (by decide) (by omega))
      rintro ⟨o,it'⟩ ho
      simp only at ho
      subst o
      have he : (bytes path.val).drop (it.count.val * 20) = [] := List.drop_eq_nil_of_le (by simp [bytes]; change path.length ≤ _; omega)
      simp [finish, tailClimb, he, Spec.chunks, show ([] : Spec.Bytes).toChunks 20 = [] by rfl] at h
      simpa [Spec.climb, Spec.chunks, Spec.N, WP.spec_ok] using h
  · exact ⟨hce,rfl⟩

end Equivalence
