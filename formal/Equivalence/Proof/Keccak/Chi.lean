import Equivalence.Proof.Keccak.Lane

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 850000

open leanSphincs.Model leanSphincs.Keccak leansphincs.keccak


def chi (s : KeccakState) : KeccakState := Vector.ofFn fun i =>
  lane s i ^^^ (~~~ lane s (i.val - i.val%5 + (i.val+1)%5) &&&
    lane s (i.val - i.val%5 + (i.val+2)%5))

theorem chi_lane (s : KeccakState) (j : Nat) (hj : j < 25) : lane (chi s) j =
    lane s j ^^^ (~~~ lane s (j - j%5 + (j+1)%5) &&& lane s (j - j%5 + (j+2)%5)) := by
  simp [chi,lane,Array.getD,hj]

def rowOffsets : Slice Usize := Array.to_slice
  (Aeneas.Std.Array.make 5#usize [0#usize, 5#usize, 10#usize, 15#usize, 20#usize])

theorem rows (st : Lanes) :
    keccak_f_loop0_loop0 ⟨rowOffsets, 0⟩ st ⦃ a => state a = chi (state st) ⦄ := by
  unfold keccak_f_loop0_loop0
  apply loop.spec_decr_nat (fun (it,_) => 5 - it.i)
    (fun (it,s) => it.slice = rowOffsets ∧ it.i ≤ 5 ∧ ∀ j : Nat, j < 25 →
      lane (state s) j = if j < it.i * 5 then lane (chi (state st)) j else lane (state st) j)
  · rintro ⟨⟨v,k⟩,s⟩ h
    simp only [keccak_f_loop0_loop0.body, core.slice.iter.IteratorSliceIter.next] at *
    obtain ⟨rfl,hk,he⟩ := h
    split
    · rename_i hi
      have hlt : k < 5 := hi
      have hrow : (rowOffsets[k]'hlt).val = k * 5 := by interval_cases k <;> rfl
      simp only [bind_ok]
      generalize rowOffsets[k] = r at *
      have hr' : r.val + 5 ≤ 25 := by omega
      have hm : r.val % 5 = 0 := by omega
      step*
      refine ⟨by omega,?_,by omega⟩
      intro j hj
      have get (a : Lanes) (k : Nat) (hk : k < a.val.length) :
          word a.val[k] = lane (state a) k := (state_lane a k (by simpa using hk)).symm
      have wx (x y z : U64) (h : z.bv = x.bv ^^^ y.bv) : word z = word x ^^^ word y := by
        unfold word; rw [h]; rfl
      have wa (x y z : U64) (h : z.bv = x.bv &&& y.bv) : word z = word x &&& word y := by
        unfold word; rw [h]; rfl
      have wn (x : U64) : word (~~~x) = ~~~word x := rfl
      simp only [a_post,s4_post,s3_post,s2_post,s1_post,lane_set _ _ _ j hj,
        wx _ _ _ i5_post1,
        wx _ _ _ i11_post1,
        wx _ _ _ i18_post1,
        wx _ _ _ i23_post1,
        wx _ _ _ i27_post1,
        wa _ _ _ i4_post1,
        wa _ _ _ i10_post1,
        wa _ _ _ i16_post1,
        wa _ _ _ i21_post1,
        wa _ _ _ i25_post1,
        i1_post,i7_post,i13_post,i20_post,i24_post,wn,
        a0_post,a1_post,i3_post,i6_post,i9_post,i12_post,i15_post,i17_post,i19_post,i22_post,i26_post,
        get,i_post,i2_post,i8_post,i14_post]
      clear * - he hr' hm hj i_post i2_post i8_post hrow
      have fresh (a : Lanes) (k : Usize) (x : U64) (n : Nat) (hn : n < 25)
          (h : k.val ≠ n) : lane (state (a.set k x)) n = lane (state a) n := by
        rw [lane_set _ _ _ _ hn,ite_eq_right h]
      have old (n : Nat) (hn : n < 25) (h : r.val ≤ n) :
          lane (state s) n = lane (state st) n := by rw [he _ hn,ite_eq_right (by omega)]
      simp (disch := omega) only [fresh,old]
      rw [he j hj]
      split_ifs <;> try omega
      all_goals try with_reducible rfl
      all_goals
        rw [chi_lane _ j hj]
        apply congrArg₂ (· ^^^ ·)
        · apply congrArg (lane (state st)); omega
        apply congrArg₂ (· &&& ·)
        · apply congrArg (~~~·); apply congrArg (lane (state st)); omega
        · apply congrArg (lane (state st)); omega
    · rename_i hi
      have hge : ¬k < 5 := hi
      step*
      apply lanes_ext
      intro j hj
      rw [he j hj,ite_eq_left (by scalar_tac)]
  · simp

end Equivalence
