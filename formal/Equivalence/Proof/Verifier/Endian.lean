import Equivalence.Proof.Bridge

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

open leanSphincs.Spec

theorem append_byte (xs : Bytes) (a : UInt8) :
    toNat (xs ++ [a]) = 256 * toNat xs + a.toNat := by simp [toNat]

theorem drop_low (xs ys : Bytes) :
    toNat (xs ++ ys) / 2 ^ (8 * ys.length) = toNat xs := by
  induction ys using List.reverseRecOn with
  | nil => simp
  | append_singleton ys a ih =>
    rw [← List.append_assoc, append_byte, List.length_append, List.length_singleton,
      Nat.mul_add, Nat.mul_one, pow_add, Nat.mul_comm (2 ^ _), ← Nat.div_div_eq_div_mul]
    change (256 * _ + a.toNat) / 256 / _ = _
    rw [Nat.mul_add_div (by decide : 0 < 256), Nat.div_eq_of_lt a.toNat_lt, Nat.add_zero, ih]

theorem byte_at (xs : Bytes) (i : Nat) (hi : i < xs.length) :
    toNat xs / 2 ^ (8 * (xs.length - (i+1))) % 256 = xs[i].toNat := by
  have h := drop_low (xs.take (i+1)) (xs.drop (i+1))
  rw [List.take_append_drop, List.length_drop, ← List.take_append_getElem hi, append_byte] at h
  rw [h, Nat.mul_add_mod, Nat.mod_eq_of_lt xs[i].toNat_lt]

theorem nibble (xs : Bytes) (hl : xs.length = 32) (i : Nat) (hi : i < 40) :
    toNat xs / 2^(256 - 4*(i+1)) % 16 =
      (xs[i/2]'(by omega)).toNat / 2^(4-4*(i%2)) % 16 := by
  rw [← byte_at xs (i/2) (by omega)]
  have he : 256 - 4*(i+1) = 8 * (xs.length - (i/2+1)) + (4-4*(i%2)) := by omega
  rw [he, pow_add, ← Nat.div_div_eq_div_mul]
  rcases show i%2 = 0 ∨ i%2 = 1 by omega with h|h <;> simp [h]
  omega

theorem keccak_len (data : Bytes) : (run (keccak256 data)).length = 32 := by
  simp [keccak256, Keccak.digestBytes, List.length_flatMap, Keccak.wordBytes]

theorem store_next (xs : List Usize) (i : Nat) (hi : i < xs.length) (x : Usize) :
    ((xs.set i x).take (i+1)).map UScalar.val =
      (xs.take i).map UScalar.val ++ [x.val] := by
  rw [← List.take_append_getElem (show i < (xs.set i x).length by simpa),
      List.take_set_of_le (Nat.le_refl _), List.getElem_set_self]
  simp

theorem asByte (x : U8) : x.val.toUInt8.toNat = x.val := by
  simp [Nat.toUInt8]

@[step] theorem widen (x : U8) : lift (core.convert.num.FromUsizeU8.from x)
    ⦃ y => y.val = x.val ⦄ := (WP.spec_ok _).mpr (core.convert.num.FromUsizeU8.from_val_eq x)

end Equivalence
