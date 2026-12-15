import Generated
import Scheme.Spec

open Aeneas Aeneas.Std Result
open leansphincs

namespace Equivalence
open leanSphincs

set_option maxHeartbeats 2000000

theorem parameters :
    params.N.val = Spec.N ∧ params.LAYERS.val.map UScalar.val = Spec.LAYERS ∧
    params.K.val = Spec.K ∧ params.A.val = Spec.A ∧ params.V.val = Spec.V ∧
    params.W.val = Spec.W ∧ params.T.val = Spec.T ∧ params.MESSAGE_LEN.val = Spec.MSG_LEN ∧
    params.FRAME.val.map (fun b => b.val.toUInt8) = Spec.FRAME := by
  decide +kernel

theorem lengths :
    params.PUBLIC_KEY_LEN ⦃ n => n.val = 2 * Spec.N ⦄ ∧
    params.SIGNATURE_LEN ⦃ n => n.val = Spec.SIG ⦄ := by
  simp only [params.PUBLIC_KEY_LEN, params.SIGNATURE_LEN, params.FORS_LEN, params.OPENING_LEN,
    params.WOTS_LEN, params.LAYERS, params.N, params.K, params.A, params.V]
  constructor <;> step*
  all_goals simp_all [Spec.N, Spec.SIG, Spec.K, Spec.A, Spec.V, Spec.LAYERS]
  all_goals scalar_tac

/-- Both digit sums and layer offsets are small enough to fit on every target. -/
theorem sum (x : Slice Usize) (ns : List Nat) (he : x.val.map UScalar.val = ns)
    (hlen : ns.length ≤ 40) (hbound : ∀ i, ∀ hi : i < ns.length, ns[i] ≤ 20) :
    verify.sum x ⦃ total => total.val = ns.sum ⦄ := by
  unfold verify.sum SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  simp only [bind_ok, verify.sum_loop]
  apply loop.spec_decr_nat (fun (it,_) => ns.length-it.i)
    (fun (it,s) => it.slice = x ∧ s.val = (ns.take it.i).sum ∧ s.val ≤ it.i*20)
  · rintro ⟨⟨v,k⟩,s⟩ h
    simp only [verify.sum_loop.body, core.slice.iter.IteratorSliceIter.next] at *
    obtain ⟨hv,hs,hb⟩ := h
    subst v
    have hn : x.val.length = ns.length := by rw [← he,List.length_map]
    split
    · rename_i hi
      have hk : k < x.val.length := hi
      have hkn : k < ns.length := by omega
      have hd : (x[k]'hi).val = ns[k] := by
        have h := congrArg (fun l => l[k]?) he
        change x.val[k].val = ns[k]
        simpa [List.getElem?_eq_getElem, hk, hkn] using h
      have hsmall := hbound k hkn
      simp only [bind_ok]
      step as ⟨t,ht⟩
      rw [← List.take_append_getElem hkn, List.sum_append]
      simp only [List.sum_singleton,ht,← hs]
      omega
    · rename_i hi
      have hk : x.val.length ≤ k := Nat.le_of_not_gt hi
      rw [List.take_of_length_le (by omega)] at hs
      step*
  · simp

/-- At each valid layer the tree and leaf agree, and the public parameter is preserved. -/
theorem position (p : Aeneas.Std.Array U8 20#usize) (index layer : Usize)
    (hl : layer.val < Spec.LAYERS.length) :
    verify.position p index layer ⦃ atPos =>
      atPos.p = p ∧ atPos.layer = layer ∧
      (atPos.tree.val, atPos.leaf.val) = Spec.position index.val layer.val ⦄ := by
  unfold verify.position params.LAYERS
  simp [Spec.LAYERS] at hl
  -- Bound each shift and show that even the largest leaf modulus fits in a usize.
  have hw : 20 < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  have hs : 1048576 < Usize.size := by scalar_tac
  have hs' : 32 < Usize.size := by omega
  step
  step with sum s (Spec.LAYERS.take layer.val)
  · simp_all [Spec.LAYERS]
  · intro j hj
    simp [Spec.LAYERS] at hj
    have hj' : j < 3 := by omega
    interval_cases j <;> simp [Spec.LAYERS]
  step*
  all_goals
    rcases show layer.val = 0 ∨ layer.val = 1 ∨ layer.val = 2 by omega with h | h | h
    all_goals
      simp_all [Spec.position, Spec.LAYERS, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hs']
    all_goals omega

/-- Encoding agrees for all machine words, including values wider than the target fields. -/
theorem adrs (layer tree : Usize) (typ : U8) (keypair word2 word3 : Usize) :
    leansphincs.hash.adrs layer tree typ keypair word2 word3 ⦃ addr =>
      addr.val.map (fun b => b.val.toUInt8) =
        Spec.adrs layer.val tree.val typ.val keypair.val word2.val word3.val ⦄ := by
  unfold leansphincs.hash.adrs
  step*
  simp [*, List.setSlice!, Spec.adrs, Spec.be, List.range_succ]
  simp only [BitVec.toBEBytes, BitVec.toLEBytes, Nat.reduceSub, Nat.reduceGT, ↓reduceIte]
  simp [Function.comp_def]
  have byte (b : BitVec 8) : (UScalar.mk b : U8).val = b.toNat := rfl
  simp only [byte]
  have num (x : Usize) : x.val = (x.bv : BitVec System.Platform.numBits).toNat := rfl
  -- Moving a one-byte shift past a truncation removes one byte of the modulus.
  have div (x n : Nat) (h : 256 ∣ n) : x % n / 256 = x / 256 % (n / 256) := by
    obtain ⟨k, rfl⟩ := h
    rw [Nat.mod_mul_right_div_self, Nat.mul_div_cancel_left _ (by decide)]
  simp only [← UInt8.toNat_inj, UInt8.toNat_ofNat', num, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simp (disch := decide) only [div, Nat.mod_mod_of_dvd, Nat.div_div_eq_div_mul,
    Nat.reducePow, Nat.reduceMul, Nat.reduceDiv, and_self]

end Equivalence
