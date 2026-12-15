import Equivalence.Proof.Bridge

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

open leansphincs.hash

theorem th_spec (hk : KeccakCorrect) (p : Hash) (addr : Buf 22#usize) (x : Slice U8) :
    th p addr x ⦃ y => bytes y.val = run (Spec.th (bytes p.val) (bytes addr.val) (bytes x.val)) ⦄ := by
  unfold KeccakCorrect at hk
  unfold th
  step*
  simp_all [Spec.th, Spec.N, bytes]

theorem posTh (hk : KeccakCorrect) (pos : Position) (typ : U8) (j k : Usize) (x : Slice U8) :
    pos.th typ j k x ⦃ y => bytes y.val = run (Spec.th (bytes pos.p.val)
      (Spec.adrs pos.layer.val pos.tree.val typ.val pos.leaf.val j.val k.val) (bytes x.val)) ⦄ := by
  unfold Position.th Position.adrs
  step with Equivalence.adrs
  step with th_spec hk
  simp_all [bytes]

theorem chain (hk : KeccakCorrect) (pos : Position) (i : Usize) (v : Hash) (start stop : Usize) :
    verify.chain pos i v start stop ⦃ out =>
      bytes out.val = run (Spec.chain (bytes pos.p.val) pos.layer.val pos.tree.val
        pos.leaf.val i.val (bytes v.val) start.val stop.val) ⦄ := by
  let f (x : Hash) (j : Usize) := run (Spec.chain (bytes pos.p.val) pos.layer.val pos.tree.val
    pos.leaf.val i.val (bytes x.val) j.val stop.val)
  unfold verify.chain verify.chain_loop
  apply loop.spec_decr_nat (fun (_, j) => stop.val - j.val) (fun (x,j) => f x j = f v start)
  · rintro ⟨x,j⟩ h
    simp only [verify.chain_loop.body] at *
    split
    · rename_i hlt
      step
      step with posTh hk
      step
      constructor
      · apply Eq.trans _ h
        unfold f Spec.chain
        have hn : stop.val - j.val = (stop.val - (j.val+1)) + 1 := by scalar_tac
        rw [hn, List.range'_succ, List.foldlM_cons, run_bind]
        simp_all [hash.CHAIN, Spec.CHAIN]
      · scalar_tac
    · rename_i hge
      simp [f, Spec.chain, Nat.sub_eq_zero_of_le (show stop.val ≤ j.val by scalar_tac)] at h
      simpa [Spec.chain] using h
  · rfl

end Equivalence
