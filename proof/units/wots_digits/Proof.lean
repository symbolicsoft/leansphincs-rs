module
prelude
public import Expected
import Proof.Common

public section

/-!
# Proof: WOTS+C Nibble Extraction & Target-Sum Filter (`units/wots_digits`)

Proves total correctness, memory safety, digit bounds, and exact equivalence to
`Spec.Model` (`specDigits`, `specDigitsSum`, `specDigitsFromHash`) for:
- `verify::unpack_digits` (`Captured.body_0`)
- `verify::digits_sum` (`Captured.body_1`)
- `verify::digits_from_hash` (`Captured.body_2`)
-/

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Spec.Model
open Anneal.InitLemmas Anneal.MirWp Anneal.MirSymExec.V2 Anneal.LoopInvV2 Anneal.CallSummaryV2 Anneal.SccSharding
open Proof.Common

/-! ## Pure Big-Endian Nibble Decomposition Lemmas -/

private theorem toNat_foldl_shift (acc : Nat) :
    ∀ xs : List UInt8,
      xs.foldl (fun n byte => 256 * n + byte.toNat) acc =
        acc * Nat.pow 256 xs.length + toNat xs
  | [] => by simp [toNat]
  | b :: rest => by
    unfold toNat
    dsimp only [List.foldl, List.length]
    rw [toNat_foldl_shift (256 * acc + b.toNat) rest,
        toNat_foldl_shift (256 * 0 + b.toNat) rest]
    have h0 : 256 * 0 + b.toNat = b.toNat := by omega
    have hPow : Nat.pow 256 (rest.length + 1) = Nat.pow 256 rest.length * 256 := rfl
    rw [h0, Nat.add_mul, hPow]
    have hAssoc : 256 * acc * Nat.pow 256 rest.length = acc * (Nat.pow 256 rest.length * 256) := by
      rw [Nat.mul_comm 256 acc, Nat.mul_assoc, Nat.mul_comm 256 (Nat.pow 256 rest.length)]
    rw [hAssoc]; omega

private theorem toNat_cons (b : UInt8) (rest : List UInt8) :
    toNat (b :: rest) = b.toNat * Nat.pow 256 rest.length + toNat rest := by
  unfold toNat
  dsimp only [List.foldl]
  have h0 : 256 * 0 + b.toNat = b.toNat := by omega
  rw [h0]
  exact toNat_foldl_shift b.toNat rest

private theorem pow256_eq_pow2 : ∀ k : Nat, Nat.pow 256 k = Nat.pow 2 (8 * k)
  | 0 => rfl
  | k + 1 => by
    have hL : Nat.pow 256 (k + 1) = Nat.pow 256 k * 256 := rfl
    have hR : 8 * (k + 1) = 8 * k + 8 := by omega
    rw [hL, pow256_eq_pow2 k, hR, nat_pow_add]

private theorem toNat_lt_pow2 : ∀ xs : List UInt8, toNat xs < Nat.pow 2 (8 * xs.length)
  | [] => by decide
  | b :: rest => by
    rw [toNat_cons, pow256_eq_pow2]
    have hBLt : b.toNat < 256 := Proof.Common.u8_toNat_lt b
    have hRLt := toNat_lt_pow2 rest
    dsimp only [List.length]
    have hR : 8 * (rest.length + 1) = 8 * rest.length + 8 := by omega
    rw [hR, nat_pow_add, Nat.mul_comm (Nat.pow 2 (8 * rest.length)) (Nat.pow 2 8)]
    have hP8 : Nat.pow 2 8 = 256 := rfl
    rw [hP8]
    have hMul : (b.toNat + 1) * Nat.pow 2 (8 * rest.length) ≤ 256 * Nat.pow 2 (8 * rest.length) :=
      Nat.mul_le_mul_right _ hBLt
    rw [Nat.add_mul, Nat.one_mul] at hMul
    omega

private def sliceNibble (n s : Nat) : Nat := (n / Nat.pow 2 s) % 16

private def nibbleShifts : Nat → List Nat
  | 0 => []
  | m + 1 => (8 * m + 4) :: (8 * m) :: nibbleShifts m

private def byteNibbles : List UInt8 → List Nat
  | [] => []
  | b :: rest => b.toNat / 16 :: b.toNat % 16 :: byteNibbles rest

private theorem nibbleShifts_bound : ∀ m s, s ∈ nibbleShifts m → s + 4 ≤ 8 * m
  | 0, _, h => by cases h
  | m + 1, s, h => by
    dsimp only [nibbleShifts] at h
    cases h with
    | head => omega
    | tail _ h1 =>
      cases h1 with
      | head => omega
      | tail _ h2 =>
        have ih := nibbleShifts_bound m s h2
        omega

private theorem sliceNibble_cons_hi (b : UInt8) (rest : List UInt8) :
    sliceNibble (toNat (b :: rest)) (8 * rest.length + 4) = b.toNat / 16 := by
  unfold sliceNibble
  rw [toNat_cons, pow256_eq_pow2, nat_pow_add, ← Nat.div_div_eq_div_mul]
  have hPos : 0 < Nat.pow 2 (8 * rest.length) := Nat.pow_pos (by decide)
  rw [Nat.mul_comm b.toNat (Nat.pow 2 (8 * rest.length)),
      Nat.mul_add_div hPos, Nat.div_eq_of_lt (toNat_lt_pow2 rest), Nat.add_zero]
  have hP4 : Nat.pow 2 4 = 16 := rfl
  rw [hP4]
  have hBLt := Proof.Common.u8_toNat_lt b
  exact Nat.mod_eq_of_lt (by omega)

private theorem sliceNibble_cons_lo (b : UInt8) (rest : List UInt8) :
    sliceNibble (toNat (b :: rest)) (8 * rest.length) = b.toNat % 16 := by
  unfold sliceNibble
  rw [toNat_cons, pow256_eq_pow2]
  have hPos : 0 < Nat.pow 2 (8 * rest.length) := Nat.pow_pos (by decide)
  rw [Nat.mul_comm b.toNat (Nat.pow 2 (8 * rest.length)),
      Nat.mul_add_div hPos, Nat.div_eq_of_lt (toNat_lt_pow2 rest), Nat.add_zero]

private theorem sliceNibble_cons_tail (b : UInt8) (rest : List UInt8) {s : Nat}
    (hS : s + 4 ≤ 8 * rest.length) :
    sliceNibble (toNat (b :: rest)) s = sliceNibble (toNat rest) s := by
  unfold sliceNibble
  rw [toNat_cons, pow256_eq_pow2]
  have hE : 8 * rest.length = s + ((8 * rest.length - s - 4) + 4) := by omega
  have hPow : Nat.pow 2 (8 * rest.length) =
      Nat.pow 2 s * (Nat.pow 2 (8 * rest.length - s - 4) * 16) := by
    conv => lhs; rw [hE]
    rw [nat_pow_add, nat_pow_add]
  have hPos : 0 < Nat.pow 2 s := Nat.pow_pos (by decide)
  rw [hPow, ← Nat.mul_assoc, Nat.mul_comm b.toNat (Nat.pow 2 s), Nat.mul_assoc,
      Nat.mul_add_div hPos, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_mod_self_right]

private theorem list_map_congr {α β : Type} {f g : α → β} :
    ∀ xs : List α, (∀ x, x ∈ xs → f x = g x) → xs.map f = xs.map g
  | [], _ => rfl
  | x :: xs, h => by
    dsimp only [List.map]
    rw [h x (.head _), list_map_congr xs (fun y hy => h y (.tail _ hy))]

private theorem nibbleShifts_map_eq :
    ∀ bs : List UInt8,
      (nibbleShifts bs.length).map (sliceNibble (toNat bs)) = byteNibbles bs
  | [] => rfl
  | b :: rest => by
    dsimp only [List.length, nibbleShifts, List.map, byteNibbles]
    rw [sliceNibble_cons_hi, sliceNibble_cons_lo]
    have hTail : (nibbleShifts rest.length).map (sliceNibble (toNat (b :: rest))) =
        (nibbleShifts rest.length).map (sliceNibble (toNat rest)) :=
      list_map_congr (nibbleShifts rest.length) fun s hs =>
        sliceNibble_cons_tail b rest (nibbleShifts_bound rest.length s hs)
    rw [hTail, nibbleShifts_map_eq rest]

private theorem specDigits_eq_nibbles (h : List UInt8) (hLen : h.length = 18) :
    specDigits h = byteNibbles h := by
  have hShifts : (List.range V).map (fun i => 144 - 4 * (i + 1)) = nibbleShifts 18 := rfl
  have hMapComp : ∀ (xs : List Nat) (f : Nat → Nat) (g : Nat → Nat),
      xs.map (fun i => g (f i)) = (xs.map f).map g := by
    intro xs f g
    induction xs with
    | nil => rfl
    | cons x xr ih => dsimp only [List.map]; rw [ih]
  unfold specDigits
  change (List.range V).map (fun i => sliceNibble (toNat h) (144 - 4 * (i + 1))) = _
  rw [hMapComp (List.range V) (fun i => 144 - 4 * (i + 1)) (sliceNibble (toNat h)),
      hShifts, ← hLen]
  exact nibbleShifts_map_eq h

private theorem byteNibbles_lt16 :
    ∀ (bs : List UInt8) (n : Nat), n ∈ byteNibbles bs → n < 16
  | [], _, h => by cases h
  | b :: rest, n, h => by
    have hBLt := Proof.Common.u8_toNat_lt b
    dsimp only [byteNibbles] at h
    cases h with
    | head => omega
    | tail _ h1 =>
      cases h1 with
      | head => omega
      | tail _ h2 => exact byteNibbles_lt16 rest n h2

private theorem listGetD_lt_of_mem {xs : List Nat} {bound : Nat}
    (hMem : ∀ n, n ∈ xs → n < bound) :
    ∀ i, i < xs.length → listGetD xs i 0 < bound := by
  induction xs with
  | nil => intro i hi; cases hi
  | cons x xr ih =>
    intro i hi
    cases i with
    | zero => exact hMem x (.head _)
    | succ i' =>
      exact ih (fun n hn => hMem n (.tail _ hn)) i' (Nat.lt_of_succ_lt_succ hi)

private theorem byteNibbles_len :
    ∀ bs : List UInt8, (byteNibbles bs).length = 2 * bs.length
  | [] => rfl
  | b :: rest => by
    dsimp only [byteNibbles, List.length]
    rw [byteNibbles_len rest]; omega

private theorem specDigits_lt16 (h : List UInt8) (hLen : h.length = 18) :
    ∀ i, i < V → listGetD (specDigits h) i 0 < W := by
  rw [specDigits_eq_nibbles h hLen]
  intro i hi
  have hL : (byteNibbles h).length = V := by rw [byteNibbles_len, hLen]; rfl
  exact listGetD_lt_of_mem (byteNibbles_lt16 h) i (by rw [hL]; exact hi)

private theorem specDigits_all_lt64 (h : List UInt8) (hLen : h.length = 18) :
    ∀ n, n ∈ specDigits h → n < Nat.pow 2 64 := by
  rw [specDigits_eq_nibbles h hLen]
  intro n hn
  exact Nat.lt_trans (byteNibbles_lt16 h n hn) (by decide)

private theorem specDigits_len (h : List UInt8) (hLen : h.length = 18) :
    (specDigits h).length = 36 := by
  rw [specDigits_eq_nibbles h hLen, byteNibbles_len, hLen]

private theorem nibble_pair_le30 (b : UInt8) : b.toNat / 16 + b.toNat % 16 ≤ 30 := by
  have hBLt := Proof.Common.u8_toNat_lt b
  omega

private theorem byteNibbles_sum_le :
    ∀ bs : List UInt8, listNatSum (byteNibbles bs) ≤ 30 * bs.length
  | [] => by decide
  | b :: rest => by
    have hP := nibble_pair_le30 b
    have ih := byteNibbles_sum_le rest
    dsimp only [byteNibbles, listNatSum, List.length]
    omega

private theorem specDigitsSum_le (h : List UInt8) (hLen : h.length = 18) :
    specDigitsSum h ≤ V * (W - 1) := by
  unfold specDigitsSum
  rw [specDigits_eq_nibbles h hLen]
  have hLe := byteNibbles_sum_le h
  rw [hLen] at hLe
  exact hLe

/-! ## Shared Symbolic Sub-expressions for `body_0` and `body_1` -/

private abbrev hashArgTys : List MirTy :=
  [.ref .shared (.array tyU8 18)]

private abbrev hLoad : SymValV2 :=
  .load .entry (.arg 0) (.array tyU8 18)

private abbrev hByte (k : Nat) : SymValV2 :=
  .projIndex 18 k hLoad

private abbrev hiNib (k : Nat) : SymValV2 :=
  .intCast tyUsize (.binOp .shr (hByte k) (.conc (.scalar ⟨.i32, true, BitVec.ofNat 128 4⟩)))

private abbrev loNib (k : Nat) : SymValV2 :=
  .intCast tyUsize (.binOp .bitAnd (hByte k) (.conc (.scalar ⟨.i8, false, BitVec.ofNat 128 15⟩)))

private abbrev pairSum (k : Nat) : SymValV2 :=
  .binOp .add (hiNib k) (loNib k)

private theorem eval_hiNib {args : List Val} {base : MemoryState} {h : List UInt8}
    (hLd : hLoad.evalFrom args base = some (bytesVal h)) (hLen : h.length = 18)
    {k : Nat} (hk : k < 18) :
    (hiNib k).evalFrom args base = some (usizeVal ((listGetD h k 0).toNat / 16)) := by
  have hB := eval_projIndex_bytesVal hLd hLen hk
  have hShr := eval_u8_shr hB (shift := 4) (by decide)
  have hCast := eval_u8_cast_usize hShr
  have hBLt := Proof.Common.u8_toNat_lt (listGetD h k 0)
  rw [uint8_ofNat_toNat] at hCast
  have hP4 : Nat.pow 2 4 = 16 := rfl
  rw [hP4, Nat.mod_eq_of_lt (by omega)] at hCast
  exact hCast

private theorem eval_loNib {args : List Val} {base : MemoryState} {h : List UInt8}
    (hLd : hLoad.evalFrom args base = some (bytesVal h)) (hLen : h.length = 18)
    {k : Nat} (hk : k < 18) :
    (loNib k).evalFrom args base = some (usizeVal ((listGetD h k 0).toNat % 16)) := by
  have hB := eval_projIndex_bytesVal hLd hLen hk
  have hAnd := eval_u8_and_mask 4 hB (by decide)
  have hCast := eval_u8_cast_usize hAnd
  have hBLt := Proof.Common.u8_toNat_lt (listGetD h k 0)
  rw [uint8_ofNat_toNat] at hCast
  have hP4 : Nat.pow 2 4 = 16 := rfl
  rw [hP4, Nat.mod_eq_of_lt (by omega)] at hCast
  exact hCast

private theorem eval_pairSum {args : List Val} {base : MemoryState} {h : List UInt8}
    (hLd : hLoad.evalFrom args base = some (bytesVal h)) (hLen : h.length = 18)
    {k : Nat} (hk : k < 18) :
    (pairSum k).evalFrom args base =
      some (usizeVal ((listGetD h k 0).toNat / 16 + (listGetD h k 0).toNat % 16)) := by
  have hHi := eval_hiNib hLd hLen hk
  have hLo := eval_loNib hLd hLen hk
  have hLe := nibble_pair_le30 (listGetD h k 0)
  exact eval_usize_add hHi hLo (Nat.lt_of_le_of_lt hLe (by decide))

/-! ## Body 0: `verify::unpack_digits` -/

private abbrev unpackRetElems : List SymValV2 :=
  [ hiNib 0,  loNib 0,  hiNib 1,  loNib 1,  hiNib 2,  loNib 2,
    hiNib 3,  loNib 3,  hiNib 4,  loNib 4,  hiNib 5,  loNib 5,
    hiNib 6,  loNib 6,  hiNib 7,  loNib 7,  hiNib 8,  loNib 8,
    hiNib 9,  loNib 9,  hiNib 10, loNib 10, hiNib 11, loNib 11,
    hiNib 12, loNib 12, hiNib 13, loNib 13, hiNib 14, loNib 14,
    hiNib 15, loNib 15, hiNib 16, loNib 16, hiNib 17, loNib 17 ]

private abbrev unpackRetSv : SymValV2 := .array unpackRetElems
private abbrev unpackRetCuts : SymCutConfigV2 := ⟨[], [], [(0, 383)]⟩

set_option maxRecDepth 4096 in
private theorem unpack_admitted :
    BodyStaticAdmittedV2 Captured.program Captured.body_0 = true := rfl

set_option maxRecDepth 4096 in
private theorem unpack_clean_leaf :
    bodyIsCleanLeafV2 Captured.body_0 = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem unpack_cut_summary :
    symCutSummary (symObsCheckEntry hashArgTys)
      (symExecTreeV2 Captured.body_0 unpackRetCuts 390 (initSymFrameV2 0 Captured.body_0) []) =
      some (0, 0, 0, 383, true, true,
        .val unpackRetSv :: .val (.arg 0) :: List.replicate 127 .dead) := rfl

private theorem unpack_ret_eval {args : List Val} {base : MemoryState} {h : List UInt8}
    (hLd : hLoad.evalFrom args base = some (bytesVal h)) (hLen : h.length = 18) :
    unpackRetSv.evalFrom args base = some (usizesVal (specDigits h)) := by
  rw [specDigits_eq_nibbles h hLen]
  cases h with | nil => cases hLen | cons b0 r1 =>
  cases r1 with | nil => cases hLen | cons b1 r2 =>
  cases r2 with | nil => cases hLen | cons b2 r3 =>
  cases r3 with | nil => cases hLen | cons b3 r4 =>
  cases r4 with | nil => cases hLen | cons b4 r5 =>
  cases r5 with | nil => cases hLen | cons b5 r6 =>
  cases r6 with | nil => cases hLen | cons b6 r7 =>
  cases r7 with | nil => cases hLen | cons b7 r8 =>
  cases r8 with | nil => cases hLen | cons b8 r9 =>
  cases r9 with | nil => cases hLen | cons b9 r10 =>
  cases r10 with | nil => cases hLen | cons b10 r11 =>
  cases r11 with | nil => cases hLen | cons b11 r12 =>
  cases r12 with | nil => cases hLen | cons b12 r13 =>
  cases r13 with | nil => cases hLen | cons b13 r14 =>
  cases r14 with | nil => cases hLen | cons b14 r15 =>
  cases r15 with | nil => cases hLen | cons b15 r16 =>
  cases r16 with | nil => cases hLen | cons b16 r17 =>
  cases r17 with | nil => cases hLen | cons b17 r18 =>
  cases r18 with | cons _ _ => cases hLen | nil =>
  have hC := evalSymValsV2From_cons args base
  rw [SymValV2.evalFrom_array]
  have hList : evalSymValsV2From args base unpackRetElems =
      some ([ usizeVal (b0.toNat / 16), usizeVal (b0.toNat % 16),
              usizeVal (b1.toNat / 16), usizeVal (b1.toNat % 16),
              usizeVal (b2.toNat / 16), usizeVal (b2.toNat % 16),
              usizeVal (b3.toNat / 16), usizeVal (b3.toNat % 16),
              usizeVal (b4.toNat / 16), usizeVal (b4.toNat % 16),
              usizeVal (b5.toNat / 16), usizeVal (b5.toNat % 16),
              usizeVal (b6.toNat / 16), usizeVal (b6.toNat % 16),
              usizeVal (b7.toNat / 16), usizeVal (b7.toNat % 16),
              usizeVal (b8.toNat / 16), usizeVal (b8.toNat % 16),
              usizeVal (b9.toNat / 16), usizeVal (b9.toNat % 16),
              usizeVal (b10.toNat / 16), usizeVal (b10.toNat % 16),
              usizeVal (b11.toNat / 16), usizeVal (b11.toNat % 16),
              usizeVal (b12.toNat / 16), usizeVal (b12.toNat % 16),
              usizeVal (b13.toNat / 16), usizeVal (b13.toNat % 16),
              usizeVal (b14.toNat / 16), usizeVal (b14.toNat % 16),
              usizeVal (b15.toNat / 16), usizeVal (b15.toNat % 16),
              usizeVal (b16.toNat / 16), usizeVal (b16.toNat % 16),
              usizeVal (b17.toNat / 16), usizeVal (b17.toNat % 16) ]) :=
    hC _ _ _ _ (eval_hiNib hLd rfl (by decide : 0 < 18))
    (hC _ _ _ _ (eval_loNib hLd rfl (by decide : 0 < 18))
    (hC _ _ _ _ (eval_hiNib hLd rfl (by decide : 1 < 18))
    (hC _ _ _ _ (eval_loNib hLd rfl (by decide : 1 < 18))
    (hC _ _ _ _ (eval_hiNib hLd rfl (by decide : 2 < 18))
    (hC _ _ _ _ (eval_loNib hLd rfl (by decide : 2 < 18))
    (hC _ _ _ _ (eval_hiNib hLd rfl (by decide : 3 < 18))
    (hC _ _ _ _ (eval_loNib hLd rfl (by decide : 3 < 18))
    (hC _ _ _ _ (eval_hiNib hLd rfl (by decide : 4 < 18))
    (hC _ _ _ _ (eval_loNib hLd rfl (by decide : 4 < 18))
    (hC _ _ _ _ (eval_hiNib hLd rfl (by decide : 5 < 18))
    (hC _ _ _ _ (eval_loNib hLd rfl (by decide : 5 < 18))
    (hC _ _ _ _ (eval_hiNib hLd rfl (by decide : 6 < 18))
    (hC _ _ _ _ (eval_loNib hLd rfl (by decide : 6 < 18))
    (hC _ _ _ _ (eval_hiNib hLd rfl (by decide : 7 < 18))
    (hC _ _ _ _ (eval_loNib hLd rfl (by decide : 7 < 18))
    (hC _ _ _ _ (eval_hiNib hLd rfl (by decide : 8 < 18))
    (hC _ _ _ _ (eval_loNib hLd rfl (by decide : 8 < 18))
    (hC _ _ _ _ (eval_hiNib hLd rfl (by decide : 9 < 18))
    (hC _ _ _ _ (eval_loNib hLd rfl (by decide : 9 < 18))
    (hC _ _ _ _ (eval_hiNib hLd rfl (by decide : 10 < 18))
    (hC _ _ _ _ (eval_loNib hLd rfl (by decide : 10 < 18))
    (hC _ _ _ _ (eval_hiNib hLd rfl (by decide : 11 < 18))
    (hC _ _ _ _ (eval_loNib hLd rfl (by decide : 11 < 18))
    (hC _ _ _ _ (eval_hiNib hLd rfl (by decide : 12 < 18))
    (hC _ _ _ _ (eval_loNib hLd rfl (by decide : 12 < 18))
    (hC _ _ _ _ (eval_hiNib hLd rfl (by decide : 13 < 18))
    (hC _ _ _ _ (eval_loNib hLd rfl (by decide : 13 < 18))
    (hC _ _ _ _ (eval_hiNib hLd rfl (by decide : 14 < 18))
    (hC _ _ _ _ (eval_loNib hLd rfl (by decide : 14 < 18))
    (hC _ _ _ _ (eval_hiNib hLd rfl (by decide : 15 < 18))
    (hC _ _ _ _ (eval_loNib hLd rfl (by decide : 15 < 18))
    (hC _ _ _ _ (eval_hiNib hLd rfl (by decide : 16 < 18))
    (hC _ _ _ _ (eval_loNib hLd rfl (by decide : 16 < 18))
    (hC _ _ _ _ (eval_hiNib hLd rfl (by decide : 17 < 18))
    (hC _ _ _ _ (eval_loNib hLd rfl (by decide : 17 < 18)) rfl)))))))))))))))))))))))))))))))))))
  rw [hList]; rfl

set_option maxRecDepth 4096 in
private theorem unpack_wp_at_ret {p : Program} {cm : CallerMemory} {base : MemoryState}
    {hPtr : PtrVal} {h : List UInt8}
    (hBody : Trusted.MirSemantics.getElem? p.bodies 0 = some Captured.body_0)
    (hCM : validCallerMemory cm = true)
    (hBaseScope : memInCallerScope cm base)
    (hChkPtr : checkValV2 (.ptr hPtr) (.ref .shared (.array tyU8 18)) = true)
    (hRef : refsValidInMem base (.ref .shared (.array tyU8 18)) (.ptr hPtr) = true)
    (hRead : readMemPtrV2 base (.array tyU8 18) hPtr = .ok (bytesVal h))
    (hLen : h.length = 18) :
    let args : List Val := [.ptr hPtr]
    let expected := usizesVal (specDigits h)
    ∃ fuel, wpReachV2 p
      (fun s => ∃ ls, s = stateV2 (frameV2 0 0 383 ls) cm base ∧
        Trusted.MirSemantics.getElem? ls 0 = some (.immediate (some expected)) ∧
        deallocateFrameLocalsV2 base ls = .ok base)
      fuel
      (stateV2 (frameV2 0 0 0 (initLocalsLoop Captured.body_0 args 0 Captured.body_0.locals)) cm base) := by
  intro args expected
  have hMatch : checkArgsMatchV2 args hashArgTys = true := by
    dsimp only [args, hashArgTys, checkArgsMatchV2]; rw [hChkPtr]; rfl
  have hRefs : refsValidInMemList base hashArgTys args = true := by
    dsimp only [args, hashArgTys, refsValidInMemList]; rw [hRef]; rfl
  have hArgLen : ∀ k, k < Captured.body_0.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? args k = some v := by
    intro k hk; cases k with | zero => exact ⟨_, rfl⟩ | succ k1 =>
    exact False.elim (Nat.not_lt_zero k1 (Nat.lt_of_succ_lt_succ hk))
  let stopP : State → Prop := fun s =>
    ∃ ls, s = stateV2 (frameV2 0 0 383 ls) cm base ∧
      Trusted.MirSemantics.getElem? ls 0 = some (.immediate (some expected)) ∧
      deallocateFrameLocalsV2 base ls = .ok base
  let onCB : BasicBlockId → FrameState → MemoryState → Prop := fun _ fr ms =>
    stopP (stateV2 fr cm ms)
  let ⟨fr, obs, hTree, hDef, hBlk, hSt, hMem, hObs, hLocs⟩ := symCutSummary_sound unpack_cut_summary
  have hConc0 := initSymFrameV2_concretizeFrom (defId := 0) (body := Captured.body_0) (base := base) hArgLen
  refine symExecTreeV2WithTrees_wpUntilOkV2 (p := p) (body := Captured.body_0)
    (q := ⟨args, cm⟩) (base := base) (cuts := unpackRetCuts) (stop := stopP)
    (post := fun _ => False) (onCutBlock := onCB) (onCutCall := fun _ _ _ _ _ _ => False)
    hCM hBaseScope
    (fun _ fr ms h => ⟨0, wpUntilV2_stop h⟩)
    (fun _ _ _ _ _ _ h => False.elim h)
    hBody rfl (initSymFrameV2_locals_wf 0 Captured.body_0) hConc0 hTree ?_
  have hLd : hLoad.evalFrom args base = some (bytesVal h) := eval_load_entry_arg (k := 0) rfl hRead
  have hRet := unpack_ret_eval hLd hLen
  have hSl0 : (SymSlotV2.val unpackRetSv).concretizeFrom args base = some (.immediate (some expected)) := by
    dsimp only [SymSlotV2.concretizeFrom]; rw [hRet]
  have hSl1 : (SymSlotV2.val (.arg 0)).concretizeFrom args base = some (.immediate (some (.ptr hPtr))) := by
    dsimp only [SymSlotV2.concretizeFrom]; rw [SymValV2.evalFrom_arg]; rfl
  have hConcEnd : concretizeLocalsV2From args base fr.locals =
      some (.immediate (some expected) :: .immediate (some (.ptr hPtr)) :: List.replicate 127 .dead) := by
    unfold concretizeLocalsV2From
    rw [binTreeToListMapOpt_eq_listMapOpt, hLocs]
    exact listMapOpt_symSlot_cons _ _ _ _ hSl0
      (listMapOpt_symSlot_cons _ _ _ _ hSl1
        (listMapOpt_symSlot_replicate_dead args base 127))
  refine ⟨symObsCheckEntry_sound hMatch hRefs hObs,
          base, frameV2 0 0 383 (.immediate (some expected) :: .immediate (some (.ptr hPtr)) :: List.replicate 127 .dead),
          ?_, ?_, _, rfl, rfl, deallocateFrameLocalsV2_of_concretize hConcEnd⟩
  · rw [hMem]; rfl
  · dsimp only [SymFrameV2.concretizeFrom]; rw [hConcEnd, hDef, hBlk, hSt]

set_option maxRecDepth 4096 in
private theorem unpack_verified (q : Query) (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    ∃ (hPtr : PtrVal) (h : List UInt8),
      q.args = [.ptr hPtr] ∧
      readByteArray q.callerMem N hPtr = some h ∧
      h.length = N ∧
      (∀ i, i < V → listGetD (specDigits h) i 0 < W) ∧
      WellFormedV2 (entryProgForBody Captured.program 0) q ∧
      returnsExact Captured.program 0 q ⟨usizesVal (specDigits h), q.callerMem⟩ := by
  have hArgTys : (Captured.body_0.locals.drop 1).take Captured.body_0.argumentCount = hashArgTys := rfl
  have hMatch : checkArgsMatchV2 q.args hashArgTys = true := by rw [← hArgTys]; exact hValid.2.1
  have hRefs0 : refsValidInMemList (entryMemoryWithCaller q.callerMem) hashArgTys q.args = true := by
    have hR := hValid.2.2.1; rw [hArgTys] at hR; exact hR
  rcases q with ⟨args, cm⟩
  cases args with | nil => cases hMatch | cons a0 r1 =>
  have hP0 := (Bool.and_eq_true _ _).mp hMatch
  cases r1 with | cons _ _ => cases hP0.2 | nil =>
  let ⟨hPtr, hEqP, _⟩ := checkValV2_ref_array_inv hP0.1
  subst hEqP
  have hRefH : refsValidInMem (entryMemoryWithCaller cm) (.ref .shared (.array tyU8 18)) (.ptr hPtr) = true :=
    ((Bool.and_eq_true _ _).mp hRefs0).1
  let ⟨h, _, _, hLen, _, _, _, _, _, hReadH, hReadArr⟩ := refValid_byteArray_inv rfl hRefH
  refine ⟨hPtr, h, rfl, hReadArr, hLen, specDigits_lt16 h hLen, ?_⟩
  let ctx : BodyCtx := ⟨Captured.program, 0, Captured.body_0⟩
  have hInit := ctx.initStateV2_ok_frameV2 rfl unpack_admitted hValid rfl
  let base := entryMemoryWithCaller cm
  let expected := usizesVal (specDigits h)
  let ⟨_, hWp⟩ := unpack_wp_at_ret (p := entryProgForBody Captured.program 0) (cm := cm) (base := base)
    rfl hValid.1 (memInCallerScope_entry cm) hP0.1 hRefH hReadH hLen
  have hRuns : RunsV2 (entryProgForBody Captured.program 0) (fun o => o = .returned ⟨expected, cm⟩)
      (stateV2 (frameV2 0 0 0 (initLocalsLoop Captured.body_0 [.ptr hPtr] 0 Captured.body_0.locals)) cm base) := by
    refine wpUntilV2_to_runsV2 ⟨_, wpUntilV2_mono (fun _ h => h) (fun _ h => False.elim h) (fun _ h => h) hWp⟩ ?_
    intro s ⟨ls, hS, hLs0, _⟩
    rw [hS]
    have hDsLen := specDigits_len h hLen
    have hR := refsValidInMem_usizesVal base (specDigits h); rw [hDsLen] at hR
    have hSp := valueAccessSpans_usizesVal base (specDigits h); rw [hDsLen] at hSp
    exact runsV2_done (evalStepV2_return_entry_any hValid.1 rfl rfl rfl rfl rfl rfl rfl hLs0 hR (by rw [hSp]; rfl)) rfl
  let ⟨_, hExec⟩ := execProgV2_of_runsV2 hInit hRuns
  let ⟨hWf, hBeh, hNdiv, hPost⟩ := spec_and_behaviorV2_of_exec_eq hExec
  exact ⟨hWf, hNdiv, hBeh, hPost _ rfl⟩

set_option maxRecDepth 4096 in
private theorem unpack_callee_returns {p : Program} {dst : Place} {t : BasicBlockId}
    {stack : List FrameState} {cm : CallerMemory} {base : MemoryState}
    {hPtr : PtrVal} {h : List UInt8}
    (hBody : Trusted.MirSemantics.getElem? p.bodies 0 = some Captured.body_0)
    (hCM : validCallerMemory cm = true)
    (hBaseScope : memInCallerScope cm base)
    (hChkPtr : checkValV2 (.ptr hPtr) (.ref .shared (.array tyU8 18)) = true)
    (hRef : refsValidInMem base (.ref .shared (.array tyU8 18)) (.ptr hPtr) = true)
    (hRead : readMemPtrV2 base (.array tyU8 18) hPtr = .ok (bytesVal h))
    (hLen : h.length = 18) :
    let expected := usizesVal (specDigits h)
    ∃ fuel, wpUntilV2 p
      (CalleeReturnsV2 p 0 dst t stack cm (fun r memD => r = expected ∧ memD = base))
      (fun _ => False) (fun _ => False) fuel
      (mkStateV2 (calleeFrameV2 0
        (initLocalsLoop Captured.body_0 [.ptr hPtr] 0 Captured.body_0.locals) dst t :: stack) cm base) := by
  intro expected
  let ⟨fuel, hWp⟩ := unpack_wp_at_ret (p := p) (cm := cm) (base := base)
    hBody hCM hBaseScope hChkPtr hRef hRead hLen
  have hLift := wpReachV2_lift_callee (dst := dst) (t := t) (stack := stack) hBody unpack_clean_leaf rfl rfl hWp
  have hDsLen := specDigits_len h hLen
  refine ⟨fuel, wpUntilV2_mono ?_ (fun _ h => h) (fun _ h => h) hLift⟩
  intro s ⟨frEnd, mEnd, hS, _, _, ls, hFr, hLs0, hDealloc⟩
  cases hFr
  rw [hS]
  have hR := refsValidInMem_usizesVal base (specDigits h); rw [hDsLen] at hR
  have hSp := valueAccessSpans_usizesVal base (specDigits h); rw [hDsLen] at hSp
  refine ⟨setRetMeta (some dst) (some t) (frameV2 0 0 383 ls), Captured.body_0,
    _, .array tyUsize 36, expected, base,
    rfl, rfl, rfl, rfl, ?_, hBody, rfl, rfl, rfl, rfl, rfl, rfl, hLs0, hDealloc, hR, ?_, rfl, rfl⟩
  · unfold activeFrameBody; exact hBody
  · change spansPairwiseDisjoint (valueAccessSpans base (.array tyUsize 36) expected) = true
    rw [hSp]; rfl

/-! ## Body 1: `verify::digits_sum` -/

private abbrev sumRetSv : SymValV2 :=
  (List.range 17).foldl (fun acc i => .binOp .add acc (pairSum (i + 1))) (pairSum 0)

private abbrev sumRetCuts : SymCutConfigV2 := ⟨[], [], [(0, 485)]⟩

set_option maxRecDepth 4096 in
private theorem sum_admitted :
    BodyStaticAdmittedV2 Captured.program Captured.body_1 = true := rfl

set_option maxRecDepth 4096 in
private theorem sum_clean_leaf :
    bodyIsCleanLeafV2 Captured.body_1 = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem sum_cut_summary :
    symCutSummary (symObsCheckEntry hashArgTys)
      (symExecTreeV2 Captured.body_1 sumRetCuts 495 (initSymFrameV2 1 Captured.body_1) []) =
      some (0, 1, 0, 485, true, true,
        .val sumRetSv :: .val (.arg 0) :: List.replicate 161 .dead) := rfl

private theorem sum_ret_eval {args : List Val} {base : MemoryState} {h : List UInt8}
    (hLd : hLoad.evalFrom args base = some (bytesVal h)) (hLen : h.length = 18) :
    sumRetSv.evalFrom args base = some (usizeVal (specDigitsSum h)) := by
  unfold specDigitsSum
  rw [specDigits_eq_nibbles h hLen]
  have hStep : ∀ (acc : SymValV2) (a : Nat) (k : Nat),
      acc.evalFrom args base = some (usizeVal a) →
      a ≤ 30 * k → k < 18 →
      (SymValV2.binOp .add acc (pairSum k)).evalFrom args base =
        some (usizeVal (a + ((listGetD h k 0).toNat / 16 + (listGetD h k 0).toNat % 16))) ∧
      a + ((listGetD h k 0).toNat / 16 + (listGetD h k 0).toNat % 16) ≤ 30 * (k + 1) := by
    intro acc a k hAcc hBound hk
    have hP := eval_pairSum hLd hLen hk
    have hPair := nibble_pair_le30 (listGetD h k 0)
    have hLe : a + ((listGetD h k 0).toNat / 16 + (listGetD h k 0).toNat % 16) ≤ 30 * (k + 1) := by omega
    have hLt64 : a + ((listGetD h k 0).toNat / 16 + (listGetD h k 0).toNat % 16) < Nat.pow 2 64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans hLe (by omega : 30 * (k + 1) ≤ 540)) (by decide)
    exact ⟨eval_usize_add hAcc hP hLt64, hLe⟩
  cases h with | nil => cases hLen | cons b0 r1 =>
  cases r1 with | nil => cases hLen | cons b1 r2 =>
  cases r2 with | nil => cases hLen | cons b2 r3 =>
  cases r3 with | nil => cases hLen | cons b3 r4 =>
  cases r4 with | nil => cases hLen | cons b4 r5 =>
  cases r5 with | nil => cases hLen | cons b5 r6 =>
  cases r6 with | nil => cases hLen | cons b6 r7 =>
  cases r7 with | nil => cases hLen | cons b7 r8 =>
  cases r8 with | nil => cases hLen | cons b8 r9 =>
  cases r9 with | nil => cases hLen | cons b9 r10 =>
  cases r10 with | nil => cases hLen | cons b10 r11 =>
  cases r11 with | nil => cases hLen | cons b11 r12 =>
  cases r12 with | nil => cases hLen | cons b12 r13 =>
  cases r13 with | nil => cases hLen | cons b13 r14 =>
  cases r14 with | nil => cases hLen | cons b14 r15 =>
  cases r15 with | nil => cases hLen | cons b15 r16 =>
  cases r16 with | nil => cases hLen | cons b16 r17 =>
  cases r17 with | nil => cases hLen | cons b17 r18 =>
  cases r18 with | cons _ _ => cases hLen | nil =>
  have e0 := eval_pairSum hLd rfl (by decide : 0 < 18)
  have b0Le : (listGetD [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17] 0 0).toNat / 16 +
      (listGetD [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17] 0 0).toNat % 16 ≤ 30 * 1 :=
    nibble_pair_le30 b0
  have e1 := hStep _ _ 1 e0 b0Le (by decide)
  have e2 := hStep _ _ 2 e1.1 e1.2 (by decide)
  have e3 := hStep _ _ 3 e2.1 e2.2 (by decide)
  have e4 := hStep _ _ 4 e3.1 e3.2 (by decide)
  have e5 := hStep _ _ 5 e4.1 e4.2 (by decide)
  have e6 := hStep _ _ 6 e5.1 e5.2 (by decide)
  have e7 := hStep _ _ 7 e6.1 e6.2 (by decide)
  have e8 := hStep _ _ 8 e7.1 e7.2 (by decide)
  have e9 := hStep _ _ 9 e8.1 e8.2 (by decide)
  have e10 := hStep _ _ 10 e9.1 e9.2 (by decide)
  have e11 := hStep _ _ 11 e10.1 e10.2 (by decide)
  have e12 := hStep _ _ 12 e11.1 e11.2 (by decide)
  have e13 := hStep _ _ 13 e12.1 e12.2 (by decide)
  have e14 := hStep _ _ 14 e13.1 e13.2 (by decide)
  have e15 := hStep _ _ 15 e14.1 e14.2 (by decide)
  have e16 := hStep _ _ 16 e15.1 e15.2 (by decide)
  have e17 := hStep _ _ 17 e16.1 e16.2 (by decide)
  have hEv := e17.1
  dsimp only [listGetD] at hEv
  change (SymValV2.binOp .add (SymValV2.binOp .add (SymValV2.binOp .add (SymValV2.binOp .add
    (SymValV2.binOp .add (SymValV2.binOp .add (SymValV2.binOp .add (SymValV2.binOp .add
    (SymValV2.binOp .add (SymValV2.binOp .add (SymValV2.binOp .add (SymValV2.binOp .add
    (SymValV2.binOp .add (SymValV2.binOp .add (SymValV2.binOp .add (SymValV2.binOp .add
    (SymValV2.binOp .add (pairSum 0) (pairSum 1)) (pairSum 2)) (pairSum 3)) (pairSum 4))
    (pairSum 5)) (pairSum 6)) (pairSum 7)) (pairSum 8)) (pairSum 9)) (pairSum 10))
    (pairSum 11)) (pairSum 12)) (pairSum 13)) (pairSum 14)) (pairSum 15)) (pairSum 16))
    (pairSum 17)).evalFrom args base = _
  rw [hEv]
  apply congrArg some; apply congrArg usizeVal
  dsimp only [byteNibbles, listNatSum]
  clear hLd hLen hStep e0 b0Le e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 hEv
  omega

set_option maxRecDepth 4096 in
private theorem sum_wp_at_ret {p : Program} {cm : CallerMemory} {base : MemoryState}
    {hPtr : PtrVal} {h : List UInt8}
    (hBody : Trusted.MirSemantics.getElem? p.bodies 1 = some Captured.body_1)
    (hCM : validCallerMemory cm = true)
    (hBaseScope : memInCallerScope cm base)
    (hChkPtr : checkValV2 (.ptr hPtr) (.ref .shared (.array tyU8 18)) = true)
    (hRef : refsValidInMem base (.ref .shared (.array tyU8 18)) (.ptr hPtr) = true)
    (hRead : readMemPtrV2 base (.array tyU8 18) hPtr = .ok (bytesVal h))
    (hLen : h.length = 18) :
    let args : List Val := [.ptr hPtr]
    let expected := usizeVal (specDigitsSum h)
    ∃ fuel, wpReachV2 p
      (fun s => ∃ ls, s = stateV2 (frameV2 1 0 485 ls) cm base ∧
        Trusted.MirSemantics.getElem? ls 0 = some (.immediate (some expected)) ∧
        deallocateFrameLocalsV2 base ls = .ok base)
      fuel
      (stateV2 (frameV2 1 0 0 (initLocalsLoop Captured.body_1 args 0 Captured.body_1.locals)) cm base) := by
  intro args expected
  have hMatch : checkArgsMatchV2 args hashArgTys = true := by
    dsimp only [args, hashArgTys, checkArgsMatchV2]; rw [hChkPtr]; rfl
  have hRefs : refsValidInMemList base hashArgTys args = true := by
    dsimp only [args, hashArgTys, refsValidInMemList]; rw [hRef]; rfl
  have hArgLen : ∀ k, k < Captured.body_1.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? args k = some v := by
    intro k hk; cases k with | zero => exact ⟨_, rfl⟩ | succ k1 =>
    exact False.elim (Nat.not_lt_zero k1 (Nat.lt_of_succ_lt_succ hk))
  let stopP : State → Prop := fun s =>
    ∃ ls, s = stateV2 (frameV2 1 0 485 ls) cm base ∧
      Trusted.MirSemantics.getElem? ls 0 = some (.immediate (some expected)) ∧
      deallocateFrameLocalsV2 base ls = .ok base
  let onCB : BasicBlockId → FrameState → MemoryState → Prop := fun _ fr ms =>
    stopP (stateV2 fr cm ms)
  let ⟨fr, obs, hTree, hDef, hBlk, hSt, hMem, hObs, hLocs⟩ := symCutSummary_sound sum_cut_summary
  have hConc0 := initSymFrameV2_concretizeFrom (defId := 1) (body := Captured.body_1) (base := base) hArgLen
  refine symExecTreeV2WithTrees_wpUntilOkV2 (p := p) (body := Captured.body_1)
    (q := ⟨args, cm⟩) (base := base) (cuts := sumRetCuts) (stop := stopP)
    (post := fun _ => False) (onCutBlock := onCB) (onCutCall := fun _ _ _ _ _ _ => False)
    hCM hBaseScope
    (fun _ fr ms h => ⟨0, wpUntilV2_stop h⟩)
    (fun _ _ _ _ _ _ h => False.elim h)
    hBody rfl (initSymFrameV2_locals_wf 1 Captured.body_1) hConc0 hTree ?_
  have hLd : hLoad.evalFrom args base = some (bytesVal h) := eval_load_entry_arg (k := 0) rfl hRead
  have hRet := sum_ret_eval hLd hLen
  have hSl0 : (SymSlotV2.val sumRetSv).concretizeFrom args base = some (.immediate (some expected)) := by
    dsimp only [SymSlotV2.concretizeFrom]; rw [hRet]
  have hSl1 : (SymSlotV2.val (.arg 0)).concretizeFrom args base = some (.immediate (some (.ptr hPtr))) := by
    dsimp only [SymSlotV2.concretizeFrom]; rw [SymValV2.evalFrom_arg]; rfl
  have hConcEnd : concretizeLocalsV2From args base fr.locals =
      some (.immediate (some expected) :: .immediate (some (.ptr hPtr)) :: List.replicate 161 .dead) := by
    unfold concretizeLocalsV2From
    rw [binTreeToListMapOpt_eq_listMapOpt, hLocs]
    exact listMapOpt_symSlot_cons _ _ _ _ hSl0
      (listMapOpt_symSlot_cons _ _ _ _ hSl1
        (listMapOpt_symSlot_replicate_dead args base 161))
  refine ⟨symObsCheckEntry_sound hMatch hRefs hObs,
          base, frameV2 1 0 485 (.immediate (some expected) :: .immediate (some (.ptr hPtr)) :: List.replicate 161 .dead),
          ?_, ?_, _, rfl, rfl, deallocateFrameLocalsV2_of_concretize hConcEnd⟩
  · rw [hMem]; rfl
  · dsimp only [SymFrameV2.concretizeFrom]; rw [hConcEnd, hDef, hBlk, hSt]

set_option maxRecDepth 4096 in
private theorem sum_verified (q : Query) (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    ∃ (hPtr : PtrVal) (h : List UInt8),
      q.args = [.ptr hPtr] ∧
      readByteArray q.callerMem N hPtr = some h ∧
      h.length = N ∧
      specDigitsSum h ≤ V * (W - 1) ∧
      WellFormedV2 (entryProgForBody Captured.program 1) q ∧
      returnsExact Captured.program 1 q ⟨usizeVal (specDigitsSum h), q.callerMem⟩ := by
  have hArgTys : (Captured.body_1.locals.drop 1).take Captured.body_1.argumentCount = hashArgTys := rfl
  have hMatch : checkArgsMatchV2 q.args hashArgTys = true := by rw [← hArgTys]; exact hValid.2.1
  have hRefs0 : refsValidInMemList (entryMemoryWithCaller q.callerMem) hashArgTys q.args = true := by
    have hR := hValid.2.2.1; rw [hArgTys] at hR; exact hR
  rcases q with ⟨args, cm⟩
  cases args with | nil => cases hMatch | cons a0 r1 =>
  have hP0 := (Bool.and_eq_true _ _).mp hMatch
  cases r1 with | cons _ _ => cases hP0.2 | nil =>
  let ⟨hPtr, hEqP, _⟩ := checkValV2_ref_array_inv hP0.1
  subst hEqP
  have hRefH : refsValidInMem (entryMemoryWithCaller cm) (.ref .shared (.array tyU8 18)) (.ptr hPtr) = true :=
    ((Bool.and_eq_true _ _).mp hRefs0).1
  let ⟨h, _, _, hLen, _, _, _, _, _, hReadH, hReadArr⟩ := refValid_byteArray_inv rfl hRefH
  refine ⟨hPtr, h, rfl, hReadArr, hLen, specDigitsSum_le h hLen, ?_⟩
  let ctx : BodyCtx := ⟨Captured.program, 1, Captured.body_1⟩
  have hInit := ctx.initStateV2_ok_frameV2 rfl sum_admitted hValid rfl
  let base := entryMemoryWithCaller cm
  let expected := usizeVal (specDigitsSum h)
  let ⟨_, hWp⟩ := sum_wp_at_ret (p := entryProgForBody Captured.program 1) (cm := cm) (base := base)
    rfl hValid.1 (memInCallerScope_entry cm) hP0.1 hRefH hReadH hLen
  have hRuns : RunsV2 (entryProgForBody Captured.program 1) (fun o => o = .returned ⟨expected, cm⟩)
      (stateV2 (frameV2 1 0 0 (initLocalsLoop Captured.body_1 [.ptr hPtr] 0 Captured.body_1.locals)) cm base) := by
    refine wpUntilV2_to_runsV2 ⟨_, wpUntilV2_mono (fun _ h => h) (fun _ h => False.elim h) (fun _ h => h) hWp⟩ ?_
    intro s ⟨ls, hS, hLs0, _⟩
    rw [hS]
    exact runsV2_done (evalStepV2_return_entry_any hValid.1 rfl rfl rfl rfl rfl rfl rfl hLs0 rfl rfl) rfl
  let ⟨_, hExec⟩ := execProgV2_of_runsV2 hInit hRuns
  let ⟨hWf, hBeh, hNdiv, hPost⟩ := spec_and_behaviorV2_of_exec_eq hExec
  exact ⟨hWf, hNdiv, hBeh, hPost _ rfl⟩

set_option maxRecDepth 4096 in
private theorem sum_callee_returns {p : Program} {dst : Place} {t : BasicBlockId}
    {stack : List FrameState} {cm : CallerMemory} {base : MemoryState}
    {hPtr : PtrVal} {h : List UInt8}
    (hBody : Trusted.MirSemantics.getElem? p.bodies 1 = some Captured.body_1)
    (hCM : validCallerMemory cm = true)
    (hBaseScope : memInCallerScope cm base)
    (hChkPtr : checkValV2 (.ptr hPtr) (.ref .shared (.array tyU8 18)) = true)
    (hRef : refsValidInMem base (.ref .shared (.array tyU8 18)) (.ptr hPtr) = true)
    (hRead : readMemPtrV2 base (.array tyU8 18) hPtr = .ok (bytesVal h))
    (hLen : h.length = 18) :
    let expected := usizeVal (specDigitsSum h)
    ∃ fuel, wpUntilV2 p
      (CalleeReturnsV2 p 1 dst t stack cm (fun r memD => r = expected ∧ memD = base))
      (fun _ => False) (fun _ => False) fuel
      (mkStateV2 (calleeFrameV2 1
        (initLocalsLoop Captured.body_1 [.ptr hPtr] 0 Captured.body_1.locals) dst t :: stack) cm base) := by
  intro expected
  let ⟨fuel, hWp⟩ := sum_wp_at_ret (p := p) (cm := cm) (base := base)
    hBody hCM hBaseScope hChkPtr hRef hRead hLen
  have hLift := wpReachV2_lift_callee (dst := dst) (t := t) (stack := stack) hBody sum_clean_leaf rfl rfl hWp
  refine ⟨fuel, wpUntilV2_mono ?_ (fun _ h => h) (fun _ h => h) hLift⟩
  intro s ⟨frEnd, mEnd, hS, _, _, ls, hFr, hLs0, hDealloc⟩
  cases hFr
  rw [hS]
  refine ⟨setRetMeta (some dst) (some t) (frameV2 1 0 485 ls), Captured.body_1,
    _, tyUsize, expected, base,
    rfl, rfl, rfl, rfl, ?_, hBody, rfl, rfl, rfl, rfl, rfl, rfl, hLs0, hDealloc, rfl, rfl, rfl, rfl⟩
  unfold activeFrameBody; exact hBody

/-! ## Body 2: `verify::digits_from_hash` -/

set_option maxRecDepth 4096 in
private theorem unpack_call_admitted :
    bodyCallAdmittedV2 Captured.body_0 = true := rfl

set_option maxRecDepth 4096 in
private theorem sum_call_admitted :
    bodyCallAdmittedV2 Captured.body_1 = true := rfl

set_option maxRecDepth 4096 in
private theorem digits_from_hash_admitted :
    BodyStaticAdmittedV2 Captured.program Captured.body_2 = true := rfl

private def digitsFromHashRetVal (opt : Option (List Nat)) : Val :=
  match opt with
  | some ds => .adtVal 1 (.tuple [usizesVal ds])
  | none => .adtVal 0 (.tuple [])

private theorem specDigitsFromHash_of_eq {h : List UInt8} (hT : (specDigitsSum h == 340) = true) :
    specDigitsFromHash h = some (specDigits h) := by
  unfold specDigitsFromHash T; rw [hT]; rfl

private theorem specDigitsFromHash_of_ne {h : List UInt8} (hF : (specDigitsSum h == 340) = false) :
    specDigitsFromHash h = none := by
  unfold specDigitsFromHash T; rw [hF]; rfl

set_option maxRecDepth 4096 in
private theorem digits_from_hash_verified (q : Query) (hValid : ValidEntryArgsV2 Captured.body_2 q) :
    ∃ (hPtr : PtrVal) (h : List UInt8),
      q.args = [.ptr hPtr] ∧
      readByteArray q.callerMem N hPtr = some h ∧
      h.length = N ∧
      WellFormedV2 (entryProgForBody Captured.program 2) q ∧
      returnsExact Captured.program 2 q ⟨digitsFromHashRetVal (specDigitsFromHash h), q.callerMem⟩ := by
  have hArgTys : (Captured.body_2.locals.drop 1).take Captured.body_2.argumentCount = hashArgTys := rfl
  have hMatch : checkArgsMatchV2 q.args hashArgTys = true := by rw [← hArgTys]; exact hValid.2.1
  have hRefs0 : refsValidInMemList (entryMemoryWithCaller q.callerMem) hashArgTys q.args = true := by
    have hR := hValid.2.2.1; rw [hArgTys] at hR; exact hR
  rcases q with ⟨args, cm⟩
  cases args with | nil => cases hMatch | cons a0 r1 =>
  have hP0 := (Bool.and_eq_true _ _).mp hMatch
  cases r1 with | cons _ _ => cases hP0.2 | nil =>
  let ⟨hPtr, hEqP, _⟩ := checkValV2_ref_array_inv hP0.1
  subst hEqP
  have hRefH : refsValidInMem (entryMemoryWithCaller cm) (.ref .shared (.array tyU8 18)) (.ptr hPtr) = true :=
    ((Bool.and_eq_true _ _).mp hRefs0).1
  let ⟨h, _, _, hLen, _, _, _, _, _, hReadH, hReadArr⟩ := refValid_byteArray_inv rfl hRefH
  refine ⟨hPtr, h, rfl, hReadArr, hLen, ?_⟩
  let p := entryProgForBody Captured.program 2
  let ctx : BodyCtx := ⟨Captured.program, 2, Captured.body_2⟩
  have hInit := ctx.initStateV2_ok_frameV2 rfl digits_from_hash_admitted hValid rfl
  let base := entryMemoryWithCaller cm
  let retVal : Val := digitsFromHashRetVal (specDigitsFromHash h)
  let post : TerminalOut → Prop := fun o => o = .returned ⟨retVal, cm⟩
  have hRefOk : refValidInMem base .shared (.array tyU8 18) (.ptr hPtr) = .ok () :=
    refValidInMem_of_refsValidInMem hRefH
  have hRefOkVt : refValidInMemWithVTables [] base .shared (.array tyU8 18) (.ptr hPtr) = .ok () := hRefOk
  let sumVal := specDigitsSum h
  have hSumLe : sumVal ≤ 540 := specDigitsSum_le h hLen
  have hSumLt64 : sumVal < Nat.pow 2 64 := Nat.lt_of_le_of_lt hSumLe (by decide)
  have hSumLt128 : sumVal < Nat.pow 2 128 := Nat.lt_trans hSumLt64 (by decide)
  have hChkArgs1 : checkArgsMatchV2 [.ptr hPtr]
      ((Captured.body_1.locals.drop 1).take Captured.body_1.argumentCount) = true := by
    change (checkValV2 (.ptr hPtr) (.ref .shared (.array tyU8 18)) && true) = true
    rw [hP0.1]; rfl
  have hChkArgs0 : checkArgsMatchV2 [.ptr hPtr]
      ((Captured.body_0.locals.drop 1).take Captured.body_0.argumentCount) = true := by
    change (checkValV2 (.ptr hPtr) (.ref .shared (.array tyU8 18)) && true) = true
    rw [hP0.1]; rfl
  -- Helper: finish from `(5, 0)`
  have hFinish : ∀ (hRetRef : refsValidInMem base Captured.ty_2 retVal = true)
      (hRetSpans : spansPairwiseDisjoint (valueAccessSpans base Captured.ty_2 retVal) = true),
      ∃ f, wpUntilOkV2 p (fun _ => False) post f
        (stateV2 (frameV2 2 5 0 [.immediate (some retVal), .immediate (some (.ptr hPtr)),
          .immediate none, .dead, .dead, .dead, .dead]) cm base) := by
    intro hRetRef hRetSpans
    have hS0 : evalStepV2 p (stateV2 (frameV2 2 5 0 [.immediate (some retVal),
        .immediate (some (.ptr hPtr)), .immediate none, .dead, .dead, .dead, .dead]) cm base) =
        .step (stateV2 (frameV2 2 5 1 [.immediate (some retVal),
          .immediate (some (.ptr hPtr)), .dead, .dead, .dead, .dead, .dead]) cm base) := rfl
    have hRetStep := evalStepV2_return_entry_any (p := p) (defId := 2)
      (b := 5) (i := 1) (l := [.immediate (some retVal), .immediate (some (.ptr hPtr)),
        .dead, .dead, .dead, .dead, .dead]) (cm := cm) (retTy := Captured.ty_2) (retVal := retVal)
      hValid.1 rfl rfl rfl rfl rfl rfl rfl rfl hRetRef hRetSpans
    exact ⟨2, wpUntilV2_step_eq hS0 (wpUntilV2_done_eq hRetStep rfl)⟩
  -- bb0 stmt 3: `_4 = &(*_1)`
  have hStep03 : evalStepV2 p (stateV2 (frameV2 2 0 3
      [.immediate none, .immediate (some (.ptr hPtr)), .immediate none, .immediate none,
       .immediate none, .dead, .dead]) cm base) =
      .step (stateV2 (frameV2 2 0 4
        [.immediate none, .immediate (some (.ptr hPtr)), .immediate none, .immediate none,
         .immediate (some (.ptr hPtr)), .dead, .dead]) cm base) := by
    unfold evalStepV2
    dsimp only [p, entryProgForBody, Captured.program, Captured.body_2, activeFrameBody,
      Trusted.MirSemantics.getElem?, evalStatementV2, placeStaticTyV2, evalRvalueV2, attachCallers]
    rw [evalRefRvalueV2_deref_imm rfl rfl rfl rfl hRefOkVt]
    dsimp only [resolvePlaceDestV2, writePlaceDestV2, checkAssignCopyHazardV2]
    rw [ite_bool_false (b := !checkValV2 (.ptr hPtr) (.ref .shared (.array tyU8 18))) (by rw [hP0.1]; rfl)]
    rfl
  -- bb0 call `digits_sum` (body 1)
  let lsCall1 : List LocalSlot :=
    [.immediate none, .immediate (some (.ptr hPtr)), .immediate none, .immediate none,
     .immediate (some (.ptr hPtr)), .dead, .dead]
  let lsAfter1 : List LocalSlot :=
    [.immediate none, .immediate (some (.ptr hPtr)), .immediate none, .immediate none,
     .immediate none, .dead, .dead]
  let lsBb1 : List LocalSlot :=
    [.immediate none, .immediate (some (.ptr hPtr)), .immediate none,
     .immediate (some (usizeVal sumVal)), .immediate none, .dead, .dead]
  have hRefsCall : refsValidInMemList base [.ref .shared (.array tyU8 18)] [.ptr hPtr] = true := hRefs0
  have hSpansCall : spansPairwiseDisjoint (valueAccessSpansList base [.ref .shared (.array tyU8 18)] [.ptr hPtr]) = true :=
    hValid.2.2.2.1
  have hCall1 : evalStepV2 p (mkStateV2 [frameV2 2 0 4 lsCall1] cm base) =
      .step (mkStateV2
        [calleeFrameV2 1 (initLocalsLoop Captured.body_1 [.ptr hPtr] 0 Captured.body_1.locals) ⟨3, []⟩ 1,
         frameV2 2 0 4 lsAfter1] cm base) :=
    evalStepV2_call_ok (p := p) (caller := frameV2 2 0 4 lsCall1) (rest := []) (cm := cm)
      (mem := base) (mem1 := base) (body := Captured.body_2) (calleeBody := Captured.body_1)
      (dstTy := tyUsize) (retTy := tyUsize)
      (typedArgs := [(.ref .shared (.array tyU8 18), .ptr hPtr)])
      (locals1 := lsAfter1) (dslot := .immediate none)
      rfl rfl rfl rfl rfl (fun _ h => by cases h) rfl rfl rfl rfl rfl sum_call_admitted rfl rfl rfl rfl
      (fun h => by cases h) rfl hChkArgs1 hRefsCall hSpansCall
  have hSumRet := sum_callee_returns (p := p) (dst := ⟨3, []⟩) (t := 1)
    (stack := [frameV2 2 0 4 lsAfter1]) (cm := cm) (base := base)
    rfl hValid.1 (memInCallerScope_entry cm) hP0.1 hRefH hReadH hLen
  -- bb1 stmt 1: `_2 = (move _3 == 340usize)`
  have hEqEval : evalBinOp .eq (.scalar ⟨.isize, false, BitVec.ofNat 128 sumVal⟩)
      (.scalar ⟨.isize, false, BitVec.ofNat 128 340⟩) = .ok (.bool (sumVal == 340)) := by
    rw [(evalBinOp_cmp_eq .isize false (BitVec.ofNat 128 sumVal) (BitVec.ofNat 128 340)).1]
    have hD1 : decodeScalar ⟨.isize, false, BitVec.ofNat 128 sumVal⟩ = Int.ofNat sumVal := by
      unfold decodeScalar; dsimp only
      rw [toNat_truncateBits, bv_toNat_ofNat_of_lt hSumLt128]
      exact congrArg Int.ofNat (Nat.mod_eq_of_lt hSumLt64)
    have hD2 : decodeScalar ⟨.isize, false, BitVec.ofNat 128 340⟩ = Int.ofNat 340 := rfl
    rw [hD1, hD2, int_ofNat_beq]
  have hStep11 : evalStepV2 p (stateV2 (frameV2 2 1 1
      [.immediate none, .immediate (some (.ptr hPtr)), .immediate none,
       .immediate (some (usizeVal sumVal)), .dead, .dead, .dead]) cm base) =
      .step (stateV2 (frameV2 2 1 2
        [.immediate none, .immediate (some (.ptr hPtr)), .immediate (some (.bool (sumVal == 340))),
         .immediate none, .dead, .dead, .dead]) cm base) := by
    unfold evalStepV2
    dsimp only [p, entryProgForBody, Captured.program, Captured.body_2, activeFrameBody,
      Trusted.MirSemantics.getElem?, attachCallers]
    exact evalStatementV2_assign_ok rfl rfl (evalRvalueV2_binOp_ok rfl rfl hEqEval) rfl rfl
  -- Build `wpUntilOkV2` from bb1 (1, 0)
  have hFromBB1 : ∃ f, wpUntilOkV2 p (fun _ => False) post f (stateV2 (frameV2 2 1 0 lsBb1) cm base) := by
    cases hCmp : (sumVal == 340) with
    | true =>
      have hRetEq : retVal = .adtVal 1 (.tuple [usizesVal (specDigits h)]) := by
        dsimp only [retVal]; rw [specDigitsFromHash_of_eq hCmp]; rfl
      have hDsLen := specDigits_len h hLen
      have hDsChk : checkValV2 (usizesVal (specDigits h)) (.array tyUsize 36) = true := by
        have hC := checkValV2_usizesVal (specDigits_all_lt64 h hLen); rw [hDsLen] at hC; exact hC
      have hAdtRef : refsValidInMem base Captured.ty_2 retVal = true := by
        rw [hRetEq]
        have hR := refsValidInMem_usizesVal base (specDigits h); rw [hDsLen] at hR
        change (refsValidInMem base (.array tyUsize 36) (usizesVal (specDigits h)) && true) = true
        rw [hR]; rfl
      have hAdtSpans : spansPairwiseDisjoint (valueAccessSpans base Captured.ty_2 retVal) = true := by
        rw [hRetEq]
        have hS := valueAccessSpans_usizesVal base (specDigits h); rw [hDsLen] at hS
        unfold valueAccessSpans
        have hN : (!tyHasNestedHeapHandleV2 Captured.ty_2) = true := rfl
        rw [hN, ite_bool_true rfl]
        unfold valueAccessSpans at hS
        have hN2 : (!tyHasNestedHeapHandleV2 (.array tyUsize 36)) = true := rfl
        rw [hN2, ite_bool_true rfl] at hS
        change spansPairwiseDisjoint (refAccessSpans (.array tyUsize 36) (usizesVal (specDigits h)) ++ []) = true
        rw [hS]; rfl
      let ⟨fEnd, hEnd⟩ := hFinish hAdtRef hAdtSpans
      -- bb2 stmt 3: `_6 = &(*_1)`
      let lsCall0 : List LocalSlot :=
        [.immediate none, .immediate (some (.ptr hPtr)), .immediate none, .dead,
         .dead, .immediate none, .immediate (some (.ptr hPtr))]
      let lsAfter0 : List LocalSlot :=
        [.immediate none, .immediate (some (.ptr hPtr)), .immediate none, .dead,
         .dead, .immediate none, .immediate none]
      let lsBb3 : List LocalSlot :=
        [.immediate none, .immediate (some (.ptr hPtr)), .immediate none, .dead,
         .dead, .immediate (some (usizesVal (specDigits h))), .immediate none]
      have hStep23 : evalStepV2 p (stateV2 (frameV2 2 2 3
          [.immediate none, .immediate (some (.ptr hPtr)), .immediate none, .dead,
           .dead, .immediate none, .immediate none]) cm base) =
          .step (stateV2 (frameV2 2 2 4 lsCall0) cm base) := by
        unfold evalStepV2
        dsimp only [p, entryProgForBody, Captured.program, Captured.body_2, activeFrameBody,
          Trusted.MirSemantics.getElem?, evalStatementV2, placeStaticTyV2, evalRvalueV2, attachCallers]
        rw [evalRefRvalueV2_deref_imm rfl rfl rfl rfl hRefOkVt]
        dsimp only [resolvePlaceDestV2, writePlaceDestV2, checkAssignCopyHazardV2]
        rw [ite_bool_false (b := !checkValV2 (.ptr hPtr) (.ref .shared (.array tyU8 18))) (by rw [hP0.1]; rfl)]
        rfl
      have hCall0 : evalStepV2 p (mkStateV2 [frameV2 2 2 4 lsCall0] cm base) =
          .step (mkStateV2
            [calleeFrameV2 0 (initLocalsLoop Captured.body_0 [.ptr hPtr] 0 Captured.body_0.locals) ⟨5, []⟩ 3,
             frameV2 2 2 4 lsAfter0] cm base) :=
        evalStepV2_call_ok (p := p) (caller := frameV2 2 2 4 lsCall0) (rest := []) (cm := cm)
          (mem := base) (mem1 := base) (body := Captured.body_2) (calleeBody := Captured.body_0)
          (dstTy := .array tyUsize 36) (retTy := .array tyUsize 36)
          (typedArgs := [(.ref .shared (.array tyU8 18), .ptr hPtr)])
          (locals1 := lsAfter0) (dslot := .immediate none)
          rfl rfl rfl rfl rfl (fun _ h => by cases h) rfl rfl rfl rfl rfl unpack_call_admitted rfl rfl rfl rfl
          (fun h => by cases h) rfl hChkArgs0 hRefsCall hSpansCall
      have hUnpackRet := unpack_callee_returns (p := p) (dst := ⟨5, []⟩) (t := 3)
        (stack := [frameV2 2 2 4 lsAfter0]) (cm := cm) (base := base)
        rfl hValid.1 (memInCallerScope_entry cm) hP0.1 hRefH hReadH hLen
      have hAdtChk : checkValV2 (.adtVal 1 (.tuple [usizesVal (specDigits h)])) Captured.ty_2 = true := by
        change (checkValV2 (usizesVal (specDigits h)) (.array tyUsize 36) && true) = true
        rw [hDsChk]; rfl
      have hStep31 : evalStepV2 p (stateV2 (frameV2 2 3 1
          [.immediate none, .immediate (some (.ptr hPtr)), .immediate none, .dead,
           .dead, .immediate (some (usizesVal (specDigits h))), .dead]) cm base) =
          .step (stateV2 (frameV2 2 3 2
            [.immediate (some retVal), .immediate (some (.ptr hPtr)), .immediate none, .dead,
             .dead, .immediate none, .dead]) cm base) := by
        rw [hRetEq]
        have hRv31 : evalRvalueV2 Captured.body_2.locals
            [.immediate none, .immediate (some (.ptr hPtr)), .immediate none, .dead,
             .dead, .immediate (some (usizesVal (specDigits h))), .dead] base Captured.ty_2
            (.aggregateAdtEnum Captured.ty_2 1 [.move ⟨5, []⟩]) [] =
            .ok (.adtVal 1 (.tuple [usizesVal (specDigits h)]),
              [.immediate none, .immediate (some (.ptr hPtr)), .immediate none, .dead,
               .dead, .immediate none, .dead], base) := by
          unfold evalRvalueV2
          change (if (!true || !(checkValV2 (usizesVal (specDigits h)) (.array tyUsize 36) && true)) = true then
            Except.error FaultKind.unsupported else _) = _
          rw [ite_bool_false (b := !true || !(checkValV2 (usizesVal (specDigits h)) (.array tyUsize 36) && true))
                (by rw [hDsChk]; rfl)]
          rfl
        unfold evalStepV2
        dsimp only [p, entryProgForBody, Captured.program, Captured.body_2, activeFrameBody,
          Trusted.MirSemantics.getElem?, attachCallers]
        exact evalStatementV2_assign_ok rfl rfl hRv31 (writePlaceDestV2_local_imm_ok hAdtChk rfl rfl) rfl
      have hAfterCall0 : ∃ f, wpUntilOkV2 p (fun _ => False) post f (stateV2 (frameV2 2 2 4 lsCall0) cm base) := by
        refine wpUntilV2_call (p := p) hCall0 rfl rfl rfl rfl rfl rfl
          (let ⟨f, hf⟩ := hUnpackRet; ⟨f, wpUntilV2_mono (fun _ h => h) (fun _ h => False.elim h) (fun _ h => h) hf⟩) ?_
        intro r memD ⟨hR, hM⟩
        subst hR; subst hM
        refine ⟨lsBb3, base, writePlaceV2_imm_ok hDsChk rfl rfl, fEnd + 4, ?_⟩
        exact wpUntilV2_step_eq rfl
          (wpUntilV2_step_eq hStep31
          (wpUntilV2_step_eq rfl
          (wpUntilV2_step_eq rfl hEnd)))
      let ⟨fC0, hC0⟩ := hAfterCall0
      rw [hCmp] at hStep11
      exact ⟨fC0 + 7,
        wpUntilV2_step_eq rfl
        (wpUntilV2_step_eq hStep11
        (wpUntilV2_step_eq rfl
        (wpUntilV2_step_eq rfl
        (wpUntilV2_step_eq rfl
        (wpUntilV2_step_eq rfl
        (wpUntilV2_step_eq hStep23 hC0))))))⟩
    | false =>
      have hRetEq : retVal = .adtVal 0 (.tuple []) := by
        dsimp only [retVal]; rw [specDigitsFromHash_of_ne hCmp]; rfl
      have hAdtRef : refsValidInMem base Captured.ty_2 retVal = true := by rw [hRetEq]; rfl
      have hAdtSpans : spansPairwiseDisjoint (valueAccessSpans base Captured.ty_2 retVal) = true := by
        rw [hRetEq]; rfl
      let ⟨fEnd, hEnd⟩ := hFinish hAdtRef hAdtSpans
      have hStep41 : evalStepV2 p (stateV2 (frameV2 2 4 1
          [.immediate none, .immediate (some (.ptr hPtr)), .immediate none, .dead,
           .dead, .dead, .dead]) cm base) =
          .step (stateV2 (frameV2 2 4 2
            [.immediate (some retVal), .immediate (some (.ptr hPtr)), .immediate none, .dead,
             .dead, .dead, .dead]) cm base) := by
        rw [hRetEq]; rfl
      rw [hCmp] at hStep11
      exact ⟨fEnd + 6,
        wpUntilV2_step_eq rfl
        (wpUntilV2_step_eq hStep11
        (wpUntilV2_step_eq rfl
        (wpUntilV2_step_eq rfl
        (wpUntilV2_step_eq hStep41
        (wpUntilV2_step_eq rfl hEnd)))))⟩
  have hAfterCall1 : ∃ f, wpUntilOkV2 p (fun _ => False) post f (stateV2 (frameV2 2 0 4 lsCall1) cm base) := by
    refine wpUntilV2_call (p := p) hCall1 rfl rfl rfl rfl rfl rfl
      (let ⟨f, hf⟩ := hSumRet; ⟨f, wpUntilV2_mono (fun _ h => h) (fun _ h => False.elim h) (fun _ h => h) hf⟩) ?_
    intro r memD ⟨hR, hM⟩
    subst hR; subst hM
    let ⟨f1, h1⟩ := hFromBB1
    exact ⟨lsBb1, base, writePlaceV2_imm_ok (checkValV2_usizeVal hSumLt64) rfl rfl, f1, h1⟩
  let ⟨fC1, hC1⟩ := hAfterCall1
  have hRuns : RunsV2 p post
      (stateV2 (frameV2 2 0 0 (initLocalsLoop Captured.body_2 [.ptr hPtr] 0 Captured.body_2.locals)) cm base) :=
    wpUntilV2_to_runsV2 ⟨fC1 + 4,
      wpUntilV2_step_eq rfl
      (wpUntilV2_step_eq rfl
      (wpUntilV2_step_eq rfl
      (wpUntilV2_step_eq hStep03 hC1)))⟩
      (fun _ h => False.elim h)
  let ⟨_, hExec⟩ := execProgV2_of_runsV2 hInit hRuns
  let ⟨hWf, hBeh, hNdiv, hPost⟩ := spec_and_behaviorV2_of_exec_eq hExec
  exact ⟨hWf, hNdiv, hBeh, hPost _ rfl⟩

/-! ## Top-Level Unit Verification Theorem -/

set_option maxRecDepth 4096 in
private theorem program_no_unsafe_call : programHasUnsafeCallV2 Captured.program = false := rfl

private theorem program_unique_ids : bodiesHaveUniqueIdentities Captured.program.bodies = true := rfl

private theorem unpack_wf : ∀ q, ValidEntryArgsV2 Captured.body_0 q →
    WellFormedV2 (entryProgForBody Captured.program 0) q := fun q hV => by
  rcases unpack_verified q hV with ⟨_, _, _, _, _, _, hWf, _⟩; exact hWf

private theorem sum_wf : ∀ q, ValidEntryArgsV2 Captured.body_1 q →
    WellFormedV2 (entryProgForBody Captured.program 1) q := fun q hV => by
  rcases sum_verified q hV with ⟨_, _, _, _, _, _, hWf, _⟩; exact hWf

private theorem digits_from_hash_wf : ∀ q, ValidEntryArgsV2 Captured.body_2 q →
    WellFormedV2 (entryProgForBody Captured.program 2) q := fun q hV => by
  rcases digits_from_hash_verified q hV with ⟨_, _, _, _, _, hWf, _⟩; exact hWf

public theorem verify : Expected.claim := by
  unfold Expected.claim UnitTheoremV2 ProgramVerifiedV2 BodyVerifiedWithCallSafetyV2
  rw [program_no_unsafe_call]
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl, program_unique_ids, ?_, ?_⟩
  · intro defId body hGet
    cases defId with
    | zero =>
      have hEq : body = Captured.body_0 := Option.some.inj hGet.symm
      subst hEq
      exact bodyVerifiedV2_of_wf hGet unpack_admitted unpack_wf
    | succ d1 =>
      cases d1 with
      | zero =>
        have hEq : body = Captured.body_1 := Option.some.inj hGet.symm
        subst hEq
        exact bodyVerifiedV2_of_wf hGet sum_admitted sum_wf
      | succ d2 =>
        cases d2 with
        | zero =>
          have hEq : body = Captured.body_2 := Option.some.inj hGet.symm
          subst hEq
          exact bodyVerifiedV2_of_wf hGet digits_from_hash_admitted digits_from_hash_wf
        | succ _ =>
          change none = some body at hGet
          cases hGet
  · refine ⟨⟨0, Captured.body_0, rfl, rfl, fun q hV => ?_⟩,
            ⟨1, Captured.body_1, rfl, rfl, fun q hV => ?_⟩,
            ⟨2, Captured.body_2, rfl, rfl, fun q hV => ?_⟩⟩
    · rcases unpack_verified q hV with ⟨p0, h0, hA, hArr, hL, hLt, _, hRet⟩
      exact ⟨p0, h0, hA, hArr, hL, hLt, hRet⟩
    · rcases sum_verified q hV with ⟨p0, h0, hA, hArr, hL, hLe, _, hRet⟩
      exact ⟨p0, h0, hA, hArr, hL, hLe, hRet⟩
    · rcases digits_from_hash_verified q hV with ⟨p0, h0, hA, hArr, hL, _, hRet⟩
      refine ⟨p0, h0, hA, hArr, hL, ?_⟩
      generalize specDigitsFromHash h0 = opt at hRet ⊢
      cases opt <;> exact hRet

end Proof

end
