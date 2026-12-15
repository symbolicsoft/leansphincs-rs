import Equivalence.Proof.Verifier.Collect

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

open leansphincs.hash

theorem fors_node (hk : KeccakCorrect) (pos : Position) (h0 : pos.layer.val = 0)
    (c z i : Usize) (x : Slice U8) (hc : c.val < 17) (hz : z.val ≤ 10) (hi : i.val < 1024) :
    verify.fors_node.closure.Insts.CoreOpsFunctionFnTupleUsizeUsizeShared2SliceU8ArrayU820.call
      (pos,c) (z,i,x) ⦃ y => bytes y.val =
        run (Spec.forsNode (bytes pos.p.val) pos.tree.val pos.leaf.val c.val z.val i.val (bytes x.val)) ⦄ := by
  simp only [verify.fors_node.closure.Insts.CoreOpsFunctionFnTupleUsizeUsizeShared2SliceU8ArrayU820.call, params.A]
  have hw : 10 < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  have hp : 2^(10-z.val) ≤ 1024 := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le 10 z.val)
  have hmul : c.val * 2^(10-z.val) ≤ 17 * 1024 := Nat.mul_le_mul (by omega) hp
  have hmod := Nat.mod_eq_of_lt (show c.val * 2^(10-z.val) < Usize.size by scalar_tac)
  have ht := posTh hk
  step*
  simp_all [Nat.shiftLeft_eq, Spec.forsNode, Spec.A, Spec.FORS_TREE, hash.FORS_TREE]

abbrev forsFn := verify.fors_node.closure.Insts.CoreOpsFunctionFnTupleUsizeUsizeShared2SliceU8ArrayU820

theorem fors_path (hk : KeccakCorrect) (pos : Position) (h0 : pos.layer.val = 0)
    (c s : Usize) (v : Hash) (path : Slice U8) (hc : c.val < 17) (hs : s.val < 1024) (hp : path.length = 200) :
    verify.climb forsFn (pos,c) v s path ⦃ y =>
      bytes y.val = run (Spec.climb (Spec.forsNode (bytes pos.p.val) pos.tree.val pos.leaf.val c.val)
        (bytes v.val) s.val (Spec.chunks (bytes path.val) Spec.N)) ⦄ := by
  apply climb _ _ _ _ _ _ (by omega) (by omega)
  intro z i x hz hi
  exact fors_node hk pos h0 c z i x hc (by omega) (by omega)

def roots (pos : Position) (indices : Indices) (sig : Slice U8) :=
  ((indices.val.map UScalar.val).zip (Spec.chunks (bytes sig.val) ((Spec.A+1)*Spec.N))).zipIdx.map
    (fun ((s, opening), c) =>
      let node := Spec.forsNode (bytes pos.p.val) pos.tree.val pos.leaf.val c
      run (Spec.climb node (run (node 0 s (opening.take Spec.N))) s (Spec.chunks (opening.drop Spec.N) Spec.N)))

theorem mkNode (p : Position) (i : Usize) :
    verify.fors_node p i ⦃ n => n = (show verify.fors_node.closure from (p,i)) ⦄ := by
  unfold verify.fors_node
  exact (WP.spec_ok _).mpr rfl

theorem fors_loop (hk : KeccakCorrect) (pos : Position) (indices : Indices) (sig : Slice U8)
    (init : Buf 340#usize) (it : ChunkIter) (hz : it.count.val = 0)
    (hi : remaining sig 220 it) (h0 : pos.layer.val = 0) (hs : sig.length = 3740)
    (hb : ∀ s ∈ indices.val, s.val < 1024) :
    verify.fors_pk_from_sig_loop it pos.p pos.layer pos.tree pos.leaf indices init ⦃ out =>
      bytes out.val = (roots pos indices sig).flatten ⦄ := by
  let rs := roots pos indices sig
  have hc := Spec.toChunks_mul 220 (by decide) 17 (bytes sig.val) (by simpa [bytes] using hs)
  have hr : rs.length = 17 := by simp [rs, roots, Spec.chunks, Spec.N, Spec.A, hc]
  unfold verify.fors_pk_from_sig_loop
  apply loop.spec_decr_nat (fun (iter,_) => 17-iter.count.val)
    (fun (iter,buf) => remaining sig 220 iter ∧ Collected rs buf.val iter.count.val)
  · rintro ⟨iter,buf⟩ h
    simp only [verify.fors_pk_from_sig_loop.body, params.N] at *
    obtain ⟨hrm,h⟩ := h
    by_cases hlt : iter.count.val < 17
    · apply WP.spec_bind (chunkSome sig 220 iter hrm (by decide) (by omega))
      rintro ⟨o,next⟩ ⟨opening,ho,hop,hval,hcount,hnext⟩
      simp only at ho hcount hnext
      subst o
      have hn := fors_node hk pos h0 iter.count
      have ht := fors_path hk pos h0 iter.count
      step with mkNode as ⟨n,hn'⟩
      subst n
      step as ⟨s, hs'⟩
      have hbound : s.val < 1024 := hb s (by rw [hs']; exact List.getElem_mem _)
      step*
      refine ⟨hnext,?_,by omega⟩
      rw [s1_post2, s3_post, s2_post, Array.val_to_slice, i3_post, hcount]
      refine collect_next rs buf.val iter.count.val root (by omega) (by scalar_tac) h ?_
      rw [root_post, leaf_post]
      simp [rs, roots, Spec.chunks, Spec.N, Spec.A, hc, hs', secret_post2, secret_post3, hval, bytes]
    · apply WP.spec_bind (chunkNone sig 220 iter hrm (by decide) (by omega))
      rintro ⟨o,next⟩ ho
      simp only at ho
      subst o
      exact WP.spec_ok _ |>.mpr (collect_done rs buf.val iter.count.val h (by omega) (by scalar_tac))
  · simp [hi,hz,Collected,bytes]

theorem fors (hk : KeccakCorrect) : ForsCorrect := by
  intro pos is sig h0 hs hb
  have hl := fors_loop hk pos is sig
  have ht := posTh hk
  unfold verify.fors_pk_from_sig params.OPENING_LEN params.N params.A
  step
  step
  step with beginChunks
  simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  step*
  simp_all [roots, Spec.forsPkFromSig, run_mapM, hash.FORS_ROOTS, Spec.FORS_ROOTS, bytes]

end Equivalence
