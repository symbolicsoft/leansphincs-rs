import Equivalence.Proof.Keccak.Absorb
import Equivalence.Proof.Keccak.Finish

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

open leanSphincs.Model leanSphincs.Keccak leansphincs.keccak

abbrev intoBytes := core.convert.IntoFrom (core.convert.FromSame (Slice U8))
abbrev messageBytes (parts : Slice (Slice U8)) := parts.val.flatMap fun p => bytes p.val

theorem absorb_parts (hx : XorCorrect) (hp : PermutationCorrect)
    (parts : Slice (Slice U8)) (s : Lanes) (b : Block) :
    sponge_loop0 intoBytes ⟨parts,0⟩ s b 0#usize ⦃ t c j =>
      j.val < 136 ∧ process t c j [] = absorbAll (state s) (messageBytes parts) ⦄ := by
  unfold sponge_loop0
  apply loop.spec_decr_nat (fun (it,_,_,_) => it.slice.val.length - it.i)
    (fun (it,t,c,j) => j.val < 136 ∧
      process t c j ((it.slice.val.drop it.i).flatMap fun p => bytes p.val) =
        absorbAll (state s) (messageBytes parts))
  · rintro ⟨it,t,c,j⟩ h
    simp only [sponge_loop0.body, core.slice.iter.IteratorSliceIter.next] at *
    obtain ⟨ht,he⟩ := h
    split
    · rename_i hi
      have hi' : it.i < it.slice.val.length := hi
      rw [List.drop_eq_getElem_cons hi', List.flatMap_cons] at he
      simp only [core.convert.IntoFrom.into, core.convert.FromSame.from, bind_ok]
      step with absorb hx hp as ⟨u, d, k, hu, hu'⟩
      refine ⟨hu, ?_, by omega⟩
      rw [hu']
      exact he
    · rename_i hi
      have hn : it.slice.val.length ≤ it.i := Nat.le_of_not_gt hi
      rw [List.drop_of_length_le hn, List.flatMap_nil] at he
      step*
  · simp [process,pending,bytes,messageBytes]

theorem initial : state (Aeneas.Std.Array.repeat 25#usize 0#u64) = Vector.replicate 25 0 := by
  ext i hi
  interval_cases i <;> rfl

theorem longHash (hx : XorCorrect) (hp : PermutationCorrect) (hq : SqueezeCorrect)
    (parts : Slice (Slice U8)) (out : Slice U8) (h : out.length ≤ 32) :
    sponge (Shared0T.Insts.CoreMarkerCopy (Slice U8)) intoBytes 1#u8 parts out ⦃ a =>
      bytes a.val = (run (Spec.keccak256 (messageBytes parts))).take out.length ∧
      a.length = out.length ⦄ := by
  have ha := absorb_parts hx hp
  have hs := squeezeOnce hp hq
  unfold XorCorrect at hx
  unfold sponge RATE SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  simp only [bind_ok]
  step*
  have hl : (pending block1 «at»).length = «at».val := by
    simp [pending,bytes, Nat.min_eq_left state1_post.le]
  have hb : bytes (index_mut_back s1).val =
      pending block1 «at» ++ List.replicate (136-«at».val) 0 := by
    rw [s_post2, s1_post1, s_post1, List.setSlice!]
    simp [pending,bytes, Nat.add_sub_of_le state1_post.le]
  have hz : i = 0#u8 := i_post.trans (tailZero _ _ _ hl hb _ le_rfl state1_post)
  have hfirst : i1 = 1#u8 := by
    apply U8.bv_eq_imp_eq
    rw [i1_post1,hz]
    rfl
  rw [hfirst] at block3_post
  have hpad := pad _ _ _ state1_post hl hb _ block3_post _ i2_post _ i3_post _ i4_post
  rw [initial] at state1_post1
  rw [out1_post, state2_post, block4_post, hpad, hash_run, ← state1_post1]
  simp only [process, List.append_nil,last _ _ (show (pending block1 «at»).length < 136 by omega)]
  exact ⟨trivial,out1_post1⟩

theorem saturated (a b : Usize) :
    (core.num.Usize.saturating_add a b).val = min (UScalar.max .Usize) (a.val + b.val) := by
  change (BitVec.ofNat _ _).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  simp only [UScalar.max]
  have : 0 < 2 ^ UScalarTy.Usize.numBits := by positivity
  omega

/-- The fast path needs only the implication for totals below one full block. -/
theorem shortLength (parts : Slice (Slice U8)) :
    keccak256_parts_loop0 intoBytes ⟨parts,0⟩ 0#usize ⦃ n =>
      n.val < 136 → (messageBytes parts).length < 136 ⦄ := by
  unfold keccak256_parts_loop0
  apply loop.spec_decr_nat (fun (it,_) => it.slice.val.length - it.i)
    (fun (it,n) => n.val < 136 → n.val +
      ((it.slice.val.drop it.i).flatMap fun p => bytes p.val).length = (messageBytes parts).length)
  · rintro ⟨it,n⟩ h
    simp only [keccak256_parts_loop0.body, core.slice.iter.IteratorSliceIter.next] at *
    split
    · rename_i hi
      have hi' : it.i < it.slice.val.length := hi
      rw [List.drop_eq_getElem_cons hi', List.flatMap_cons, List.length_append] at h
      simp only [core.convert.IntoFrom.into,core.convert.FromSame.from,bind_ok,lift]
      apply (WP.spec_ok _).mpr
      simp only
      have he : it.slice.val[it.i] = it.slice[it.i] := rfl
      rw [he] at h
      have hmax : 136 ≤ UScalar.max .Usize := by scalar_tac
      simp only [saturated, Slice.len_val, Slice.length, bytes, List.length_map] at *
      omega
    · rename_i hi
      have hn : it.slice.val.length ≤ it.i := Nat.le_of_not_gt hi
      rw [List.drop_of_length_le hn, List.flatMap_nil] at h
      simp only [bind_ok]
      apply (WP.spec_ok _).mpr
      simp only
      simp only [List.length_nil,Nat.add_zero] at h
      omega
  · simp [messageBytes]

theorem pack (parts : Slice (Slice U8)) (h : (messageBytes parts).length < 136) :
    keccak256_parts_loop1 intoBytes ⟨parts,0⟩ (Aeneas.Std.Array.repeat 136#usize 0#u8) 0#usize
    ⦃ b n => (messageBytes parts).length = n.val ∧
      bytes b.val = messageBytes parts ++ List.replicate (136-n.val) 0 ⦄ := by
  unfold keccak256_parts_loop1
  apply loop.spec_decr_nat (fun (it,_,_) => it.slice.val.length - it.i)
    (fun (it,b,n) => ∃ xs : Spec.Bytes, xs.length = n.val ∧
      bytes b.val = xs ++ List.replicate (136-n.val) 0 ∧
      xs ++ (it.slice.val.drop it.i).flatMap (fun p => bytes p.val) = messageBytes parts)
  · rintro ⟨it,b,n⟩ inv
    simp only [keccak256_parts_loop1.body, core.slice.iter.IteratorSliceIter.next] at *
    obtain ⟨xs,hl,hb,he⟩ := inv
    split
    · rename_i hi
      have hi' : it.i < it.slice.val.length := hi
      rw [List.drop_eq_getElem_cons hi', List.flatMap_cons] at he
      simp only [core.convert.IntoFrom.into,core.convert.FromSame.from,bind_ok]
      have he' : it.slice.val[it.i] = it.slice[it.i] := rfl
      rw [he'] at he
      have hn := congrArg List.length he
      simp only [List.length_append,bytes,List.length_map] at hn
      generalize it.slice[it.i] = part at *
      step*
      all_goals try scalar_tac
      refine ⟨⟨xs ++ bytes part.val, ?_, ?_, ?_⟩, by omega⟩
      · simp [bytes,hl,at1_post]
      · rw [s_post2, s1_post, List.setSlice!]
        have hh : part.val.length ≤ b.val.length - n.val := by scalar_tac
        rw [Nat.min_eq_left hh, List.take_length]
        simp only [bytes,List.map_append,List.map_take,List.map_drop,hb]
        rw [List.take_left' hl, ← List.drop_drop, List.drop_left' hl, List.drop_replicate]
        rw [at1_post, Slice.len_val, Slice.length]
        congr 2
        omega
      · rw [List.append_assoc,he]
    · rename_i hi
      have hn : it.slice.val.length ≤ it.i := Nat.le_of_not_gt hi
      rw [List.drop_of_length_le hn, List.flatMap_nil,List.append_nil] at he
      step*
  · exact ⟨[],rfl,by simp [bytes],rfl⟩

theorem hash_sponge (hx : XorCorrect) (hp : PermutationCorrect) (hq : SqueezeCorrect) :
    KeccakCorrect := by
  intro n parts hn
  have hh := longHash hx hp hq
  unfold XorCorrect at hx
  unfold PermutationCorrect at hp
  unfold SqueezeCorrect at hq
  unfold keccak.keccak256 keccak256_parts RATE
  step
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  step with shortLength
  split
  · rename_i ht
    have hl := total_post ht
    step with pack parts hl
    step*
    -- The suffix is 1 when it shares the final byte with the padding bit.
    have hv : i1 = 0#u8 ∨ i1 = 1#u8 := by
      simp only [i1_post,block2_post,Array.set_val_eq,List.getElem_set]
      split
      · exact Or.inr rfl
      · exact Or.inl (tailZero _ _ _ block1_post block1_post1 _ (by omega) (by omega))
    have hlast : i2.val = (i1 ^^^ 128#u8).val := by
      rw [i2_post]
      rcases hv with rfl | rfl <;> decide
    have hpad := pad _ _ _ (by omega) block1_post block1_post1 _ block2_post _ i_post _ i1_post _ hlast
    have hs : s.length = n.val := by simp [Slice.length,s_post]
    rw [to_slice_mut_back_post, Array.from_slice_val _ _ (s1_post1.trans hs),s1_post,hs,
      state2_post,state1_post,initial,block3_post,hpad,hash_run,last _ _ hl]
  · step*
    have hl : s.length = n.val := by simp [Slice.length,s_post]
    rw [to_slice_mut_back_post, Array.from_slice_val _ _ (s1_post1.trans hl),s1_post,hl]

end Equivalence
