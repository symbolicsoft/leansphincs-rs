import Equivalence.Proof.Verifier.Endian

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

open Spec

abbrev Digest := Buf 27#usize
def field (xs : Bytes) (offset count : Nat) :=
  toNat xs / 2^(8*xs.length-(offset+count)) % 2^count

theorem field_succ (xs : Bytes) (start k : Nat) (h : start + k < 8*xs.length) :
    field xs start (k+1) = field xs start k <<< 1 +
      (xs[(start+k)/8]'(by omega)).toNat / 2^(7-(start+k)%8) % 2 := by
  let i := start+k
  have he : 8*xs.length - (start+k) = (8*xs.length - (start+(k+1))) + 1 := by omega
  have ht : 8*xs.length - (start+(k+1)) = 8*(xs.length-(i/8+1)) + (7-i%8) := by dsimp [i]; omega
  have hbit : toNat xs / 2^(8*xs.length-(start+(k+1))) % 2 =
      (xs[i/8]'(by dsimp [i]; omega)).toNat / 2^(7-i%8) % 2 := by
    rw [ht, pow_add, ← Nat.div_div_eq_div_mul, ← byte_at]
    have hr : i%8 < 8 := Nat.mod_lt _ (by decide)
    interval_cases i%8 <;> norm_num <;> omega
  unfold field
  rw [he, pow_succ', Nat.mod_mul, hbit, pow_succ, ← Nat.div_div_eq_div_mul, Nat.shiftLeft_eq]
  dsimp [i]
  omega

theorem bits (d : Digest) (start count : Usize) (hc : count.val ≤ 25)
    (hl : start.val + count.val ≤ 216) :
    verify.bits d start count ⦃ n => n.val = field (bytes d.val) start.val count.val ⦄ := by
  let xs := bytes d.val
  have hx : xs.length = 27 := by simp [xs, bytes]
  unfold verify.bits verify.bits_loop
  apply loop.spec_decr_nat (fun (_,i) => start.val + count.val - i.val)
    (fun (n,i) => start.val ≤ i.val ∧ i.val ≤ start.val + count.val ∧
      n.val = field xs start.val (i.val - start.val))
  · rintro ⟨n,i⟩ h
    simp only [verify.bits_loop.body] at *
    obtain ⟨hlo,hhi,hn⟩ := h
    step
    split
    · rename_i hi
      have hi' : i.val < start.val + count.val := by scalar_tac
      have hfield := field_succ xs start.val (i.val - start.val) (by omega)
      simp only [Nat.add_sub_of_le hlo] at hfield
      have hsize : n.val < 2^25 := by
        rw [hn]
        exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity : 0 < 2^(i.val - start.val)))
          (Nat.pow_le_pow_right (by decide) (by omega))
      step*
      · cases System.Platform.numBits_eq <;> simp [*]
      · have hm : (n.val <<< 1) < Usize.size := by rw [Nat.shiftLeft_eq]; scalar_tac
        have he : i9.val = (xs[i.val/8]'(by omega)).toNat / 2^(7-i.val%8) % 2 := by
          rw [i9_post, i8_post, UScalar.val_and, i7_post, Nat.shiftRight_eq_div_pow]
          simp only [i4_post, i3_post, i6_post, i5_post, xs, bytes, List.getElem_map, asByte]
          simp
        have hb : i9.val < 2^1 := by rw [he]; omega
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [show i10.val - start.val = i.val - start.val + 1 by omega, hfield, ← hn, n1_post,
          UScalar.val_or]
        simp [i2_post, Nat.mod_eq_of_lt hm, ← Nat.shiftLeft_add_eq_or_of_lt hb, ← he]
    · have hi : i.val - start.val = count.val := by scalar_tac
      rw [hi] at hn
      exact (WP.spec_ok _).mpr hn
  · simp [field, Nat.mod_one]

end Equivalence
