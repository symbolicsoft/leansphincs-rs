import Generated

open Aeneas Aeneas.Std Result
namespace Equivalence

abbrev Chunks := core.slice.iter.ChunksExact U8
abbrev ChunkIter := core.iter.adapters.enumerate.Enumerate Chunks

/-- The iterator contains exactly the complete chunks left after consuming the prefix. -/
def remaining (s : Slice U8) (width : Nat) (it : ChunkIter) : Prop :=
  ∀ hw : 0 < width, it.iter.chunks.map (fun x => x.val) =
    (List.toChunksExact width hw (s.val.drop (it.count.val * width))).1

theorem beginChunks (s : Slice U8) (w : Usize) (hw : 0 < w.val) :
    core.slice.Slice.chunks_exact s w ⦃ ce => remaining s w.val ⟨ce,0#usize⟩ ⦄ := by
  simp [core.slice.Slice.chunks_exact, hw, WP.spec_ok, remaining, Function.comp_def]

abbrev nextChunk := core.iter.adapters.enumerate.IteratorEnumerate.next
  (core.iter.traits.iterator.IteratorChunksExact U8)

theorem chunkSome (s : Slice U8) (w : Nat) (it : ChunkIter) (hr : remaining s w it)
    (hw : 0 < w) (h : it.count.val * w + w ≤ s.length) :
    nextChunk it ⦃ r =>
      ∃ chunk : Slice U8, r.1 = some (it.count,chunk) ∧ chunk.length = w ∧
      chunk.val = (s.val.drop (it.count.val*w)).take w ∧
      r.2.count.val = it.count.val + 1 ∧ remaining s w r.2 ⦄ := by
  rcases it with ⟨⟨chunks,rem⟩,i⟩
  simp only [Slice.length] at h
  have hlen : ¬(s.val.drop (i.val*w)).length < w := by simp; omega
  specialize hr hw
  rw [List.toChunksExact, dite_eq_right hlen] at hr
  cases chunks with
  | nil => simp at hr
  | cons c cs =>
    simp only [List.map_cons, List.cons.injEq] at hr
    obtain ⟨hc,hs⟩ := hr
    simp only [nextChunk, core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorChunksExact.next, bind_ok]
    have hi : i.val + 1 ≤ s.val.length :=
      le_trans (Nat.le_mul_of_pos_right _ hw) (by rw [Nat.succ_mul]; exact h)
    step as ⟨j,hj⟩
    refine ⟨c,rfl,?_,hc,hj,?_⟩
    · simp [Slice.length,hc,Nat.min_eq_left (show w ≤ s.val.length - i.val*w by omega)]
    · intro _
      simp only [hj, Nat.succ_mul, List.drop_drop] at hs ⊢
      exact hs

theorem chunkNone (s : Slice U8) (w : Nat) (it : ChunkIter) (hr : remaining s w it)
    (hw : 0 < w) (h : s.length ≤ it.count.val*w) :
    nextChunk it ⦃ r => r.1 = none ⦄ := by
  rcases it with ⟨⟨chunks,rem⟩,i⟩
  specialize hr hw
  rw [List.drop_of_length_le h,List.toChunksExact] at hr
  simp [hw] at hr
  subst chunks
  simp [nextChunk, core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorChunksExact.next, bind_ok,WP.spec_ok]

end Equivalence
