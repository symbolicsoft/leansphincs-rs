import Equivalence.Proof.Verifier.Layer
import Equivalence.Proof.Verifier.Collect

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

open leansphincs.hash
abbrev Digits := Aeneas.Std.Array Usize 40#usize

def DigitsCorrect : Prop := ∀ (pos : Position) (m : Hash) (counter : Buf 4#usize),
  verify.digits pos m counter ⦃ o =>
    let ds := run (Spec.digits (bytes pos.p.val) pos.layer.val pos.tree.val pos.leaf.val
      (bytes m.val) (bytes counter.val))
    o.map (fun d => d.val.map UScalar.val) = if ds.sum ≠ Spec.T then none else some ds ⦄

def ends (pos : Position) (xs : List Nat) (values : Spec.Bytes) : List Spec.Bytes :=
  (Spec.chunks values Spec.N).zipIdx.map fun (v,i) =>
    run (Spec.chain (bytes pos.p.val) pos.layer.val pos.tree.val pos.leaf.val i v (xs.getD i 0) (Spec.W-1))

theorem wots_loop (hk : KeccakCorrect) (pos : Position) (values : Slice U8) (xs : Digits)
    (init : Buf 800#usize) (it : ChunkIter) (hlen : values.length = 800)
    (h0 : it.count.val = 0) (hi : remaining values 20 it) :
    verify.wots_pk_from_sig_loop it pos.p pos.layer pos.tree pos.leaf xs init ⦃ out =>
      bytes out.val = (ends pos (xs.val.map UScalar.val) (bytes values.val)).flatten ⦄ := by
  let rs := ends pos (xs.val.map UScalar.val) (bytes values.val)
  have hc := Spec.toChunks_mul 20 (by decide) 40 (bytes values.val) (by simpa [bytes] using hlen)
  have hr : rs.length = 40 := by simp [rs, ends, Spec.chunks, Spec.N, hc]
  unfold verify.wots_pk_from_sig_loop
  apply loop.spec_decr_nat (fun (iter,_) => 40-iter.count.val)
    (fun (iter,buf) => remaining values 20 iter ∧ Collected rs buf.val iter.count.val)
  · rintro ⟨iter,buf⟩ h
    simp only [verify.wots_pk_from_sig_loop.body, params.W, params.N] at *
    obtain ⟨hrm,h⟩ := h
    by_cases hlt : iter.count.val < 40
    · apply WP.spec_bind (chunkSome values 20 iter hrm (by decide) (by omega))
      rintro ⟨o,next⟩ ⟨v,ho,hv,hval,hcount,hnext⟩
      simp only at ho hcount hnext
      subst o
      have hchain := chain hk
      step*
      refine ⟨hnext,?_,by omega⟩
      rw [s_post2, s2_post, s1_post, Array.val_to_slice, i6_post, hcount]
      refine collect_next rs buf.val iter.count.val «end» (by omega) (by scalar_tac) h ?_
      rw [end_post]
      simp [rs, ends, Spec.chunks, Spec.N, hc, hlt, Spec.W, i5_post, a1_post, hval, i4_post, List.getD, bytes]
    · apply WP.spec_bind (chunkNone values 20 iter hrm (by decide) (by omega))
      rintro ⟨o,next⟩ ho
      simp only at ho
      subst o
      exact WP.spec_ok _ |>.mpr (collect_done rs buf.val iter.count.val h (by omega) (by scalar_tac))
  · simp [hi,h0,Collected,bytes]

theorem wots (hk : KeccakCorrect) (hd : DigitsCorrect) : WotsCorrect := by
  intro pos m sig hs
  unfold DigitsCorrect at hd
  unfold verify.wots_pk_from_sig
  have ht := posTh hk
  step
  step
  step
  split
  rotate_left
  unfold params.N
  step with beginChunks
  simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  step with wots_loop hk pos values
  step*
  all_goals simp_all [Spec.wotsPkFromSig, bytes, optBytes, run_mapM, ends, hash.WOTS_PK, Spec.WOTS_PK]

end Equivalence
