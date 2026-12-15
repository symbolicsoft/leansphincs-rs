import Equivalence.Proof.Bridge

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

abbrev Indices := Aeneas.Std.Array Usize 17#usize

def DigestCorrect : Prop := ∀ (r p root : Hash) (m : Message),
  verify.digest r p root m ⦃ idx indices =>
    (idx.val, indices.val.map UScalar.val) =
      run (Spec.digest (bytes r.val) (bytes p.val) (bytes root.val) (bytes m.val)) ∧
    ∀ s ∈ indices.val, s.val < 1024 ⦄

def ForsCorrect : Prop := ∀ (pos : leansphincs.hash.Position) (is : Indices) (sig : Slice U8),
  pos.layer.val = 0 → sig.length = 3740 → (∀ s ∈ is.val, s.val < 1024) →
  verify.fors_pk_from_sig pos is sig ⦃ m =>
    bytes m.val = run (Spec.forsPkFromSig (bytes pos.p.val) pos.tree.val pos.leaf.val
      (is.val.map UScalar.val) (bytes sig.val)) ⦄

abbrev optBytes (o : Option Hash) := o.map fun m => bytes m.val

abbrev LayerIter := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Usize)
def layers (i : Usize) : LayerIter := ⟨⟨params.LAYERS.to_slice, i.val⟩, i⟩
abbrev nextLayer := core.iter.adapters.enumerate.IteratorEnumerate.next
  (core.iter.traits.iterator.IteratorSliceIter Usize)

def LayerCorrect : Prop := ∀ (p : Hash) (idx layer height stop : Usize) (m : Hash) (sig : Slice U8),
  layer.val < 3 → height.val ≤ 20 → (nextLayer (layers layer) ⦃ r => r = (some (layer, height), layers stop) ⦄) →
  804 + height.val * 20 ≤ sig.length →
  verify.VerifyingKey.root_from_sig_loop.body p idx (layers layer) sig m ⦃ r =>
    ∃ out, optBytes out = run (Spec.verifyLayer (bytes p.val) idx.val layer.val (bytes m.val)
      ((bytes sig.val).take (804 + height.val * 20))) ∧
      match out with
      | none => r = .done none
      | some v => ∃ rest : Slice U8, rest.val = sig.val.drop (804 + height.val * 20) ∧
          r = .cont (layers stop, rest, v) ⦄

@[step] theorem forsLen : params.FORS_LEN ⦃ n => n.val = 3740 ⦄ := by
  unfold params.FORS_LEN params.K params.OPENING_LEN params.A params.N
  step*

@[step] theorem wotsLen : params.WOTS_LEN ⦃ n => n.val = 804 ⦄ := by
  unfold params.WOTS_LEN params.V params.N
  step*

def accepts (vk : verify.VerifyingKey) (r : Option Hash) : Bool :=
  match r with
  | none => false
  | some root => bytes root.val == bytes vk.root.val

def encode (vk : verify.VerifyingKey) := bytes vk.p.val ++ bytes vk.root.val

theorem root (hd : DigestCorrect) (hf : ForsCorrect) (hl : LayerCorrect)
    (vk : verify.VerifyingKey) (msg : Message) (sig : Signature) :
    verify.VerifyingKey.root_from_sig vk msg sig ⦃ r =>
      accepts vk r = run (Spec.verify (encode vk) (bytes msg.val) (bytes sig.val)) ⦄ := by
  unfold DigestCorrect at hd
  unfold ForsCorrect at hf
  unfold LayerCorrect at hl
  unfold verify.VerifyingKey.root_from_sig params.N
  step
  step
  step
  step
  step
  step with hd as ⟨idx, indices, hidx, hbound⟩
  step with position as ⟨pos, hp, h0, hpos⟩
  · simp [Spec.LAYERS]
  step with hf as ⟨m, hm⟩
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, lift, bind_ok,
    verify.VerifyingKey.root_from_sig_loop]
  unfold loop
  refine WP.spec_bind (hl vk.p idx 0#usize 5#usize 1#usize m rest1 (by decide) (by decide) ?_ (by scalar_tac)) ?_
  · simp [nextLayer, layers, params.LAYERS, core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, bind_ok]
    step*
    congr 1
    scalar_tac
  rintro r ⟨o,ho,hr⟩
  rcases o with _ | v
  rotate_left
  obtain ⟨s1,h1,rfl⟩ := hr
  simp only
  unfold loop
  refine WP.spec_bind (hl vk.p idx 1#usize 5#usize 2#usize v s1 (by decide) (by decide) ?_ (by scalar_tac)) ?_
  · simp [nextLayer, layers, params.LAYERS, core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, bind_ok]
    step*
    congr 1
    scalar_tac
  rintro r ⟨o1,ho1,hr⟩
  rcases o1 with _ | w
  rotate_left
  obtain ⟨s2,h2,rfl⟩ := hr
  simp only
  unfold loop
  refine WP.spec_bind (hl vk.p idx 2#usize 20#usize 3#usize w s2 (by decide) (by decide) ?_ (by scalar_tac)) ?_
  · simp [nextLayer, layers, params.LAYERS, core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, bind_ok]
    step*
    congr 1
    scalar_tac
  rintro r ⟨o2,ho2,hr⟩
  rw [List.take_of_length_le (by simp [bytes,h2,h1,fors_post3,r_post3,s_post,i_post])] at ho2
  rcases o2 with _ | z
  rotate_left
  obtain ⟨s3,h3,rfl⟩ := hr
  simp only
  unfold loop
  have hd : nextLayer (layers 3#usize) = ok (none,layers 3#usize) := by
    simp [nextLayer, layers, params.LAYERS, core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, bind_ok]
  simp only [verify.VerifyingKey.root_from_sig_loop.body, nextLayer] at hd ⊢
  rw [hd]
  simp only [bind_ok]
  all_goals try (simp only at hr; subst r)
  all_goals
    simp_all [optBytes, bytes, WP.spec_ok]
    simp [Spec.verify, encode, bytes, Spec.N, Spec.V, Spec.K, Spec.A, Spec.MSG_LEN,
      show Spec.SIG = 6772 by decide, ← hidx, ← hpos, ← ho, accepts]
  all_goals simp only [← ho1, run_bind, run_pure]
  all_goals simp [← ho2]

theorem verifyBytes (hd : DigestCorrect) (hf : ForsCorrect) (hl : LayerCorrect)
    (key : Buf 40#usize) (msg : Message) (sig : Signature) :
    (do
      let vk ← verify.VerifyingKey.from_bytes key
      verify.VerifyingKey.verify vk msg sig) ⦃ result =>
        result = outcome (run (Spec.verify (bytes key.val) (bytes msg.val) (bytes sig.val))) ⦄ := by
  step as ⟨vk, hp, hr⟩
  have hk : encode vk = bytes key.val := by rw [encode, hp, hr, List.take_append_drop]
  unfold verify.VerifyingKey.verify
  step with root hd hf hl as ⟨r, h⟩
  rw [hk] at h
  rw [← h]
  cases r with
  | none => simp [accepts, outcome]
  | some v =>
    step as ⟨b, hb⟩
    simp only [accepts, ← hb, outcome]
    split <;> simp

end Equivalence
