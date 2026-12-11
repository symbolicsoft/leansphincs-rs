module
prelude
public import Expected
import Proof.Common

public section

/-!
# Proof: `H_msg` Digest Bit Unpacking (`units/digest`)

Proves total correctness, memory safety, range bounds, and exact equivalence to
`Spec.Model.specDigestIndex` and `Spec.Model.specDigestForsIndices` for
`verify::digest_fields` (`Captured.body_0`).
-/

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Spec.Model
open Anneal.InitLemmas Anneal.MirWp Anneal.MirSymExec.V2 Anneal.LoopInvV2
open Proof.Common

private abbrev digestArgTys : List MirTy :=
  [.ref .shared (.array tyU8 24)]

private abbrev digestLoad : SymValV2 :=
  .load .entry (.arg 0) (.array tyU8 24)

private abbrev dByte (k : Nat) : SymValV2 :=
  .projIndex 24 k digestLoad

private abbrev u8Const (n : Nat) : SymValV2 :=
  .conc (.scalar ⟨.i8, false, BitVec.ofNat 128 n⟩)

private abbrev i32Const (n : Nat) : SymValV2 :=
  .conc (.scalar ⟨.i32, true, BitVec.ofNat 128 n⟩)

private abbrev digestIndexSv : SymValV2 :=
  let b20 := SymValV2.binOp .shl (.intCast tyUsize (.binOp .bitAnd (dByte 20) (u8Const 127))) (i32Const 21)
  let b21 := SymValV2.binOp .shl (.intCast tyUsize (dByte 21)) (i32Const 13)
  let b22 := SymValV2.binOp .shl (.intCast tyUsize (dByte 22)) (i32Const 5)
  let b23 := SymValV2.intCast tyUsize (.binOp .bitAnd (dByte 23) (u8Const 31))
  .binOp .bitOr (.binOp .bitOr (.binOp .bitOr b20 b21) b22) b23

private abbrev forsGroup0 (baseIdx : Nat) : SymValV2 :=
  .binOp .bitOr
    (.binOp .shl (.intCast tyUsize (dByte baseIdx)) (i32Const 2))
    (.intCast tyUsize (.binOp .shr (dByte (baseIdx + 1)) (i32Const 6)))

private abbrev forsGroup1 (baseIdx : Nat) : SymValV2 :=
  .binOp .bitOr
    (.binOp .shl (.intCast tyUsize (.binOp .bitAnd (dByte (baseIdx + 1)) (u8Const 63))) (i32Const 4))
    (.intCast tyUsize (.binOp .shr (dByte (baseIdx + 2)) (i32Const 4)))

private abbrev forsGroup2 (baseIdx : Nat) : SymValV2 :=
  .binOp .bitOr
    (.binOp .shl (.intCast tyUsize (.binOp .bitAnd (dByte (baseIdx + 2)) (u8Const 15))) (i32Const 6))
    (.intCast tyUsize (.binOp .shr (dByte (baseIdx + 3)) (i32Const 2)))

private abbrev forsGroup3 (baseIdx : Nat) : SymValV2 :=
  .binOp .bitOr
    (.binOp .shl (.intCast tyUsize (.binOp .bitAnd (dByte (baseIdx + 3)) (u8Const 3))) (i32Const 8))
    (.intCast tyUsize (dByte (baseIdx + 4)))

private abbrev digestForsElems : List SymValV2 :=
  [ forsGroup0 0,  forsGroup1 0,  forsGroup2 0,  forsGroup3 0,
    forsGroup0 5,  forsGroup1 5,  forsGroup2 5,  forsGroup3 5,
    forsGroup0 10, forsGroup1 10, forsGroup2 10, forsGroup3 10,
    forsGroup0 15, forsGroup1 15, forsGroup2 15, forsGroup3 15 ]

private abbrev digestRetSv : SymValV2 :=
  .structVal Captured.ty_0 [digestIndexSv, .array digestForsElems]

set_option maxRecDepth 4096 in
private theorem digest_admitted :
    BodyStaticAdmittedV2 Captured.program Captured.body_0 = true := rfl

set_option maxRecDepth 16384 in
private noncomputable def digestObs : List SymObligationV2 :=
  getRetObs Captured.body_0 0 580

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem digest_sym_tree :
    symExecTreeV2 Captured.body_0 SymCutConfigV2.empty 580 (initSymFrameV2 0 Captured.body_0) [] =
      .ok (.ret Captured.ty_0 digestRetSv digestObs .entry) := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem digest_obs_ok :
    symObsCheckEntry digestArgTys digestObs = true := rfl

/-! ## Pure Bitwise & Big-Endian Arithmetic Lemmas -/

private theorem nat_lor_mul_pow2 (a b k : Nat) (hb : b < Nat.pow 2 k) :
    Nat.lor (a * Nat.pow 2 k) b = a * Nat.pow 2 k + b := by
  have hAnd : Nat.land (a * Nat.pow 2 k) b = 0 := by
    apply Anneal.NatBitwise.eq_of_testBit_eq
    intro i
    rw [Anneal.NatBitwise.testBit_land, Anneal.NatBitwise.zero_testBit]
    cases Nat.lt_or_ge i k with
    | inl hLt =>
      have hSl : a * Nat.pow 2 k = Nat.shiftLeft a k := (Nat.shiftLeft_eq a k).symm
      rw [hSl, Anneal.NatBitwise.testBit_shiftLeft,
          decide_eq_false (Nat.not_le_of_gt hLt), Bool.false_and, Bool.false_and]
    | inr hGe =>
      have hBLt : b < Nat.pow 2 i :=
        Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide : 0 < 2) hGe)
      rw [Anneal.NatBitwise.testBit_eq_false_of_lt hBLt, Bool.and_false]
  have hSum := Anneal.NatBitwise.lor_add_land (a * Nat.pow 2 k) b
  rw [hAnd, Nat.add_zero] at hSum
  exact hSum

private theorem list_foldl_append {α β : Type} (f : β → α → β) (init : β) :
    ∀ (xs ys : List α), (xs ++ ys).foldl f init = ys.foldl f (xs.foldl f init)
  | [], _ => rfl
  | x :: xs, ys => list_foldl_append f (f init x) xs ys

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

private theorem toNat_append (xs ys : List UInt8) :
    toNat (xs ++ ys) = toNat xs * Nat.pow 256 ys.length + toNat ys := by
  unfold toNat
  rw [list_foldl_append]
  exact toNat_foldl_shift (xs.foldl (fun n byte => 256 * n + byte.toNat) 0) ys

private theorem toNat_lt_pow256 :
    ∀ xs : List UInt8, toNat xs < Nat.pow 256 xs.length
  | [] => by decide
  | b :: rest => by
    have hEq := toNat_append [b] rest
    dsimp only [List.cons_append, List.nil_append] at hEq
    rw [hEq]
    have hB : toNat [b] = b.toNat := by dsimp [toNat]; omega
    have hBLt : b.toNat < 256 := Proof.Common.u8_toNat_lt b
    have hRLt := toNat_lt_pow256 rest
    dsimp only [List.length]
    have hPow : Nat.pow 256 (rest.length + 1) = Nat.pow 256 rest.length * 256 := rfl
    rw [hB, hPow, Nat.mul_comm (Nat.pow 256 rest.length) 256]
    have hMul : b.toNat * Nat.pow 256 rest.length + Nat.pow 256 rest.length ≤ 256 * Nat.pow 256 rest.length := by
      have h1 : (b.toNat + 1) * Nat.pow 256 rest.length ≤ 256 * Nat.pow 256 rest.length :=
        Nat.mul_le_mul_right _ hBLt
      rw [Nat.add_mul, Nat.one_mul] at h1
      exact h1
    omega

private theorem pow256_eq_pow2 : ∀ k : Nat, Nat.pow 256 k = Nat.pow 2 (8 * k)
  | 0 => rfl
  | k + 1 => by
    have hL : Nat.pow 256 (k + 1) = Nat.pow 256 k * 256 := rfl
    have hR : 8 * (k + 1) = 8 * k + 8 := by omega
    rw [hL, pow256_eq_pow2 k, hR, nat_pow_add]

private theorem toNat_5 (b0 b1 b2 b3 b4 : UInt8) :
    toNat [b0, b1, b2, b3, b4] =
      b0.toNat * 4294967296 + b1.toNat * 16777216 +
      b2.toNat * 65536 + b3.toNat * 256 + b4.toNat := by
  dsimp only [toNat, List.foldl]
  omega

private theorem toNat_3 (b0 b1 b2 : UInt8) :
    toNat [b0, b1, b2] = b0.toNat * 65536 + b1.toNat * 256 + b2.toNat := by
  dsimp only [toNat, List.foldl]
  omega

private theorem slice10_of_chunk (hi chunk lo shift baseShift : Nat)
    (hLo : lo < Nat.pow 2 baseShift) (hShift : shift ≤ 30) :
    ((hi * Nat.pow 2 (baseShift + 40) + chunk * Nat.pow 2 baseShift + lo) /
      Nat.pow 2 (baseShift + shift)) % 1024 = (chunk / Nat.pow 2 shift) % 1024 := by
  have hPow1 : Nat.pow 2 (baseShift + shift) = Nat.pow 2 baseShift * Nat.pow 2 shift :=
    nat_pow_add 2 baseShift shift
  have hPow2 : Nat.pow 2 (baseShift + 40) = Nat.pow 2 baseShift * Nat.pow 2 40 :=
    nat_pow_add 2 baseShift 40
  have hPosB : 0 < Nat.pow 2 baseShift := Nat.pow_pos (by decide)
  rw [hPow1, ← Nat.div_div_eq_div_mul, hPow2]
  have hNum : hi * (Nat.pow 2 baseShift * Nat.pow 2 40) + chunk * Nat.pow 2 baseShift + lo =
      Nat.pow 2 baseShift * (hi * Nat.pow 2 40 + chunk) + lo := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm hi (Nat.pow 2 baseShift), Nat.mul_assoc,
        Nat.mul_comm chunk (Nat.pow 2 baseShift)]
  rw [hNum, Nat.mul_add_div hPosB, Nat.div_eq_of_lt hLo, Nat.add_zero]
  have h40 : Nat.pow 2 40 = Nat.pow 2 shift * (Nat.pow 2 (30 - shift) * 1024) := by
    have hE : 40 = shift + ((30 - shift) + 10) := by omega
    conv => lhs; rw [hE]
    rw [nat_pow_add, nat_pow_add]
  have hPosS : 0 < Nat.pow 2 shift := Nat.pow_pos (by decide)
  rw [h40, ← Nat.mul_assoc, Nat.mul_comm hi (Nat.pow 2 shift), Nat.mul_assoc,
      Nat.mul_add_div hPosS]
  have hMul : hi * (Nat.pow 2 (30 - shift) * 1024) = (hi * Nat.pow 2 (30 - shift)) * 1024 :=
    (Nat.mul_assoc hi (Nat.pow 2 (30 - shift)) 1024).symm
  rw [hMul, Nat.add_comm, Nat.add_mul_mod_self_right]

private theorem eval_fors_group {args : List Val} {base : MemoryState}
    {bs : List UInt8} {baseIdx : Nat}
    (hLoad : digestLoad.evalFrom args base = some (bytesVal bs))
    (hLen : bs.length = 24) (hInB : baseIdx + 4 < 24) :
    let chunk := toNat [listGetD bs baseIdx 0, listGetD bs (baseIdx + 1) 0,
      listGetD bs (baseIdx + 2) 0, listGetD bs (baseIdx + 3) 0, listGetD bs (baseIdx + 4) 0]
    (forsGroup0 baseIdx).evalFrom args base = some (usizeVal ((chunk / Nat.pow 2 30) % 1024)) ∧
    (forsGroup1 baseIdx).evalFrom args base = some (usizeVal ((chunk / Nat.pow 2 20) % 1024)) ∧
    (forsGroup2 baseIdx).evalFrom args base = some (usizeVal ((chunk / Nat.pow 2 10) % 1024)) ∧
    (forsGroup3 baseIdx).evalFrom args base = some (usizeVal (chunk % 1024)) := by
  intro chunk
  have hB0 : (listGetD bs baseIdx 0).toNat < 256 := Proof.Common.u8_toNat_lt _
  have hB1 : (listGetD bs (baseIdx + 1) 0).toNat < 256 := Proof.Common.u8_toNat_lt _
  have hB2 : (listGetD bs (baseIdx + 2) 0).toNat < 256 := Proof.Common.u8_toNat_lt _
  have hB3 : (listGetD bs (baseIdx + 3) 0).toNat < 256 := Proof.Common.u8_toNat_lt _
  have hB4 : (listGetD bs (baseIdx + 4) 0).toNat < 256 := Proof.Common.u8_toNat_lt _
  have hP64 : Nat.pow 2 64 = 18446744073709551616 := by decide
  have hC : chunk = (listGetD bs baseIdx 0).toNat * 4294967296 +
      (listGetD bs (baseIdx + 1) 0).toNat * 16777216 +
      (listGetD bs (baseIdx + 2) 0).toNat * 65536 +
      (listGetD bs (baseIdx + 3) 0).toNat * 256 +
      (listGetD bs (baseIdx + 4) 0).toNat := toNat_5 _ _ _ _ _
  have hD0 := eval_projIndex_bytesVal hLoad hLen (by omega : baseIdx < 24)
  have hD1 := eval_projIndex_bytesVal hLoad hLen (by omega : baseIdx + 1 < 24)
  have hD2 := eval_projIndex_bytesVal hLoad hLen (by omega : baseIdx + 2 < 24)
  have hD3 := eval_projIndex_bytesVal hLoad hLen (by omega : baseIdx + 3 < 24)
  have hD4 := eval_projIndex_bytesVal hLoad hLen hInB
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hL := eval_usize_shl (eval_u8_cast_usize hD0) (by rw [hP64]; omega) (shift := 2) (by decide)
      (by change _ * 4 < _; rw [hP64]; omega)
    have hR := eval_u8_cast_usize (eval_u8_shr hD1 (shift := 6) (by decide))
    rw [uint8_ofNat_toNat, Nat.mod_eq_of_lt (by change _ / 64 < 256; omega)] at hR
    have hOr := eval_usize_or hL hR (by change _ * 4 < _; rw [hP64]; omega)
      (by change _ / 64 < _; rw [hP64]; omega)
      (by rw [nat_lor_mul_pow2 _ _ 2 (by change _ / 64 < 4; omega)]
          change _ * 4 + _ / 64 < _; rw [hP64]; omega)
    rw [nat_lor_mul_pow2 _ _ 2 (by change _ / 64 < 4; omega)] at hOr
    have hEq : (listGetD bs baseIdx 0).toNat * Nat.pow 2 2 +
        (listGetD bs (baseIdx + 1) 0).toNat / Nat.pow 2 6 = (chunk / Nat.pow 2 30) % 1024 := by
      change _ * 4 + _ / 64 = (chunk / 1073741824) % 1024; rw [hC]; omega
    rw [hEq] at hOr; exact hOr
  · have hA1 := eval_u8_cast_usize (eval_u8_and_mask 6 hD1 (by decide))
    rw [uint8_ofNat_toNat, Nat.mod_eq_of_lt (by change _ % 64 < 256; omega)] at hA1
    have hL := eval_usize_shl hA1 (by change _ % 64 < _; rw [hP64]; omega) (shift := 4) (by decide)
      (by change _ % 64 * 16 < _; rw [hP64]; omega)
    have hR := eval_u8_cast_usize (eval_u8_shr hD2 (shift := 4) (by decide))
    rw [uint8_ofNat_toNat, Nat.mod_eq_of_lt (by change _ / 16 < 256; omega)] at hR
    have hOr := eval_usize_or hL hR (by change _ % 64 * 16 < _; rw [hP64]; omega)
      (by change _ / 16 < _; rw [hP64]; omega)
      (by rw [nat_lor_mul_pow2 _ _ 4 (by change _ / 16 < 16; omega)]
          change _ % 64 * 16 + _ / 16 < _; rw [hP64]; omega)
    rw [nat_lor_mul_pow2 _ _ 4 (by change _ / 16 < 16; omega)] at hOr
    have hEq : (listGetD bs (baseIdx + 1) 0).toNat % Nat.pow 2 6 * Nat.pow 2 4 +
        (listGetD bs (baseIdx + 2) 0).toNat / Nat.pow 2 4 = (chunk / Nat.pow 2 20) % 1024 := by
      change _ % 64 * 16 + _ / 16 = (chunk / 1048576) % 1024; rw [hC]; omega
    rw [hEq] at hOr; exact hOr
  · have hA2 := eval_u8_cast_usize (eval_u8_and_mask 4 hD2 (by decide))
    rw [uint8_ofNat_toNat, Nat.mod_eq_of_lt (by change _ % 16 < 256; omega)] at hA2
    have hL := eval_usize_shl hA2 (by change _ % 16 < _; rw [hP64]; omega) (shift := 6) (by decide)
      (by change _ % 16 * 64 < _; rw [hP64]; omega)
    have hR := eval_u8_cast_usize (eval_u8_shr hD3 (shift := 2) (by decide))
    rw [uint8_ofNat_toNat, Nat.mod_eq_of_lt (by change _ / 4 < 256; omega)] at hR
    have hOr := eval_usize_or hL hR (by change _ % 16 * 64 < _; rw [hP64]; omega)
      (by change _ / 4 < _; rw [hP64]; omega)
      (by rw [nat_lor_mul_pow2 _ _ 6 (by change _ / 4 < 64; omega)]
          change _ % 16 * 64 + _ / 4 < _; rw [hP64]; omega)
    rw [nat_lor_mul_pow2 _ _ 6 (by change _ / 4 < 64; omega)] at hOr
    have hEq : (listGetD bs (baseIdx + 2) 0).toNat % Nat.pow 2 4 * Nat.pow 2 6 +
        (listGetD bs (baseIdx + 3) 0).toNat / Nat.pow 2 2 = (chunk / Nat.pow 2 10) % 1024 := by
      change _ % 16 * 64 + _ / 4 = (chunk / 1024) % 1024; rw [hC]; omega
    rw [hEq] at hOr; exact hOr
  · have hA3 := eval_u8_cast_usize (eval_u8_and_mask 2 hD3 (by decide))
    rw [uint8_ofNat_toNat, Nat.mod_eq_of_lt (by change _ % 4 < 256; omega)] at hA3
    have hL := eval_usize_shl hA3 (by change _ % 4 < _; rw [hP64]; omega) (shift := 8) (by decide)
      (by change _ % 4 * 256 < _; rw [hP64]; omega)
    have hR := eval_u8_cast_usize hD4
    have hOr := eval_usize_or hL hR (by change _ % 4 * 256 < _; rw [hP64]; omega)
      (by rw [hP64]; omega)
      (by rw [nat_lor_mul_pow2 _ _ 8 (by change _ < 256; omega)]
          change _ % 4 * 256 + _ < _; rw [hP64]; omega)
    rw [nat_lor_mul_pow2 _ _ 8 (by change _ < 256; omega)] at hOr
    have hEq : (listGetD bs (baseIdx + 3) 0).toNat % Nat.pow 2 2 * Nat.pow 2 8 +
        (listGetD bs (baseIdx + 4) 0).toNat = chunk % 1024 := by
      change _ % 4 * 256 + _ = chunk % 1024; rw [hC]; omega
    rw [hEq] at hOr; exact hOr

set_option maxRecDepth 4096 in
private theorem digest_fields_verified (q : Query) (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    ∃ (dPtr : PtrVal) (d : List UInt8),
      q.args = [.ptr dPtr] ∧
      readByteArray q.callerMem 24 dPtr = some d ∧
      let idx := specDigestIndex d
      let indices := specDigestForsIndices d
      idx < Nat.pow 2 28 ∧
      (∀ c, c < K → listGetD indices c 0 < Nat.pow 2 A) ∧
      WellFormedV2 (entryProgForBody Captured.program 0) q ∧
      returnsExact Captured.program 0 q
        ⟨.tuple [usizeVal idx, usizesVal indices], q.callerMem⟩ := by
  have hArgTys : (Captured.body_0.locals.drop 1).take Captured.body_0.argumentCount = digestArgTys := rfl
  have hMatch : checkArgsMatchV2 q.args digestArgTys = true := by rw [← hArgTys]; exact hValid.2.1
  have hRefs0 : refsValidInMemList (entryMemoryWithCaller q.callerMem) digestArgTys q.args = true := by
    have hR := hValid.2.2.1; rw [hArgTys] at hR; exact hR
  rcases q with ⟨args, cm⟩
  cases args with | nil => cases hMatch | cons a0 r1 =>
  have hP0 := (Bool.and_eq_true _ _).mp hMatch
  cases r1 with | cons _ _ => cases hP0.2 | nil =>
  let ⟨dPtr, hEqP, _⟩ := checkValV2_ref_array_inv hP0.1
  subst hEqP
  have hRefD : refsValidInMem (entryMemoryWithCaller cm) (.ref .shared (.array tyU8 24)) (.ptr dPtr) = true :=
    ((Bool.and_eq_true _ _).mp hRefs0).1
  let ⟨d, _, _, hDLen, _, _, _, _, _, hReadD, hReadArr⟩ := refValid_byteArray_inv rfl hRefD
  let idx := specDigestIndex d
  let indices := specDigestForsIndices d
  have hIdxLt : idx < Nat.pow 2 28 := by
    change toNat ((d.drop 20).take 3) % 8388608 * 32 + (listGetD d 23 0).toNat % 32 < 268435456
    omega
  have hForsLt : ∀ c, c < K → listGetD indices c 0 < Nat.pow 2 A := by
    intro c hc
    dsimp only [indices, specDigestForsIndices, K, A, List.range, List.range.loop, List.map] at hc ⊢
    cases c with | zero => exact Nat.mod_lt _ (by decide) | succ c =>
    cases c with | zero => exact Nat.mod_lt _ (by decide) | succ c =>
    cases c with | zero => exact Nat.mod_lt _ (by decide) | succ c =>
    cases c with | zero => exact Nat.mod_lt _ (by decide) | succ c =>
    cases c with | zero => exact Nat.mod_lt _ (by decide) | succ c =>
    cases c with | zero => exact Nat.mod_lt _ (by decide) | succ c =>
    cases c with | zero => exact Nat.mod_lt _ (by decide) | succ c =>
    cases c with | zero => exact Nat.mod_lt _ (by decide) | succ c =>
    cases c with | zero => exact Nat.mod_lt _ (by decide) | succ c =>
    cases c with | zero => exact Nat.mod_lt _ (by decide) | succ c =>
    cases c with | zero => exact Nat.mod_lt _ (by decide) | succ c =>
    cases c with | zero => exact Nat.mod_lt _ (by decide) | succ c =>
    cases c with | zero => exact Nat.mod_lt _ (by decide) | succ c =>
    cases c with | zero => exact Nat.mod_lt _ (by decide) | succ c =>
    cases c with | zero => exact Nat.mod_lt _ (by decide) | succ c =>
    cases c with | zero => exact Nat.mod_lt _ (by decide) | succ c =>
    omega
  refine ⟨dPtr, d, rfl, hReadArr, hIdxLt, hForsLt, ?_⟩
  let args0 : List Val := [.ptr dPtr]
  let base := entryMemoryWithCaller cm
  have hArgLen : ∀ k, k < Captured.body_0.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? args0 k = some v := by
    intro k hk; cases k with | zero => exact ⟨_, rfl⟩ | succ k1 =>
    exact False.elim (Nat.not_lt_zero k1 (Nat.lt_of_succ_lt_succ hk))
  refine symExecV2_exact_total (p := Captured.program) (defId := 0) (body := Captured.body_0)
    (cuts := SymCutConfigV2.empty) (fuel := 580)
    (onCutBlock := fun _ _ _ => False) (onCutCall := fun _ _ _ _ _ _ => False)
    rfl digest_admitted hValid rfl hArgLen digest_sym_tree
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h) ?_
  have hLoad : digestLoad.evalFrom args0 base = some (bytesVal d) :=
    eval_load_entry_arg (k := 0) rfl hReadD
  have hP64 : Nat.pow 2 64 = 18446744073709551616 := by decide
  -- Destructure `d` into its 24 bytes
  cases d with | nil => cases hDLen | cons d0 r1 =>
  cases r1 with | nil => cases hDLen | cons d1 r2 =>
  cases r2 with | nil => cases hDLen | cons d2 r3 =>
  cases r3 with | nil => cases hDLen | cons d3 r4 =>
  cases r4 with | nil => cases hDLen | cons d4 r5 =>
  cases r5 with | nil => cases hDLen | cons d5 r6 =>
  cases r6 with | nil => cases hDLen | cons d6 r7 =>
  cases r7 with | nil => cases hDLen | cons d7 r8 =>
  cases r8 with | nil => cases hDLen | cons d8 r9 =>
  cases r9 with | nil => cases hDLen | cons d9 r10 =>
  cases r10 with | nil => cases hDLen | cons d10 r11 =>
  cases r11 with | nil => cases hDLen | cons d11 r12 =>
  cases r12 with | nil => cases hDLen | cons d12 r13 =>
  cases r13 with | nil => cases hDLen | cons d13 r14 =>
  cases r14 with | nil => cases hDLen | cons d14 r15 =>
  cases r15 with | nil => cases hDLen | cons d15 r16 =>
  cases r16 with | nil => cases hDLen | cons d16 r17 =>
  cases r17 with | nil => cases hDLen | cons d17 r18 =>
  cases r18 with | nil => cases hDLen | cons d18 r19 =>
  cases r19 with | nil => cases hDLen | cons d19 r20 =>
  cases r20 with | nil => cases hDLen | cons d20 r21 =>
  cases r21 with | nil => cases hDLen | cons d21 r22 =>
  cases r22 with | nil => cases hDLen | cons d22 r23 =>
  cases r23 with | nil => cases hDLen | cons d23 r24 =>
  cases r24 with | cons _ _ => cases hDLen | nil =>
  -- Evaluate `digestIndexSv`
  have hEvIdx : digestIndexSv.evalFrom args0 base = some (usizeVal idx) := by
    have hD20 := eval_projIndex_bytesVal hLoad rfl (by decide : 20 < 24)
    have hD21 := eval_projIndex_bytesVal hLoad rfl (by decide : 21 < 24)
    have hD22 := eval_projIndex_bytesVal hLoad rfl (by decide : 22 < 24)
    have hD23 := eval_projIndex_bytesVal hLoad rfl (by decide : 23 < 24)
    dsimp only [listGetD, List.length] at hD20 hD21 hD22 hD23
    have h20Lt := Proof.Common.u8_toNat_lt d20; have h21Lt := Proof.Common.u8_toNat_lt d21
    have h22Lt := Proof.Common.u8_toNat_lt d22; have h23Lt := Proof.Common.u8_toNat_lt d23
    have hM20 := eval_u8_cast_usize (eval_u8_and_mask 7 hD20 (by decide))
    rw [uint8_ofNat_toNat, Nat.mod_eq_of_lt (by change d20.toNat % 128 < 256; omega)] at hM20
    have hS20 := eval_usize_shl hM20 (by change d20.toNat % 128 < _; rw [hP64]; omega) (shift := 21) (by decide)
      (by change d20.toNat % 128 * 2097152 < _; rw [hP64]; omega)
    have hS21 := eval_usize_shl (eval_u8_cast_usize hD21) (by rw [hP64]; omega) (shift := 13) (by decide)
      (by change d21.toNat * 8192 < _; rw [hP64]; omega)
    have hS22 := eval_usize_shl (eval_u8_cast_usize hD22) (by rw [hP64]; omega) (shift := 5) (by decide)
      (by change d22.toNat * 32 < _; rw [hP64]; omega)
    have hM23 := eval_u8_cast_usize (eval_u8_and_mask 5 hD23 (by decide))
    rw [uint8_ofNat_toNat, Nat.mod_eq_of_lt (by change d23.toNat % 32 < 256; omega)] at hM23
    have hO1 := eval_usize_or hS20 hS21
      (by change d20.toNat % 128 * 2097152 < _; rw [hP64]; omega)
      (by change d21.toNat * 8192 < _; rw [hP64]; omega)
      (by rw [nat_lor_mul_pow2 _ _ 21 (by change d21.toNat * 8192 < 2097152; omega)]
          change d20.toNat % 128 * 2097152 + d21.toNat * 8192 < _; rw [hP64]; omega)
    rw [nat_lor_mul_pow2 _ _ 21 (by change d21.toNat * 8192 < 2097152; omega)] at hO1
    have hPow13 : d20.toNat % Nat.pow 2 7 * Nat.pow 2 21 + d21.toNat * Nat.pow 2 13 =
        (d20.toNat % 128 * 256 + d21.toNat) * Nat.pow 2 13 := by
      change d20.toNat % 128 * 2097152 + d21.toNat * 8192 = (d20.toNat % 128 * 256 + d21.toNat) * 8192; omega
    rw [hPow13] at hO1
    have hO2 := eval_usize_or hO1 hS22
      (by change (d20.toNat % 128 * 256 + d21.toNat) * 8192 < _; rw [hP64]; omega)
      (by change d22.toNat * 32 < _; rw [hP64]; omega)
      (by rw [nat_lor_mul_pow2 _ _ 13 (by change d22.toNat * 32 < 8192; omega)]
          change (d20.toNat % 128 * 256 + d21.toNat) * 8192 + d22.toNat * 32 < _; rw [hP64]; omega)
    rw [nat_lor_mul_pow2 _ _ 13 (by change d22.toNat * 32 < 8192; omega)] at hO2
    have hPow5 : (d20.toNat % 128 * 256 + d21.toNat) * Nat.pow 2 13 + d22.toNat * Nat.pow 2 5 =
        ((d20.toNat % 128 * 256 + d21.toNat) * 256 + d22.toNat) * Nat.pow 2 5 := by
      have h13 : Nat.pow 2 13 = 256 * Nat.pow 2 5 := rfl
      rw [h13, ← Nat.mul_assoc, ← Nat.add_mul]
    rw [hPow5] at hO2
    have hO3 := eval_usize_or hO2 hM23
      (by change ((d20.toNat % 128 * 256 + d21.toNat) * 256 + d22.toNat) * 32 < _; rw [hP64]; omega)
      (by change d23.toNat % 32 < _; rw [hP64]; omega)
      (by rw [nat_lor_mul_pow2 _ _ 5 (by change d23.toNat % 32 < 32; omega)]
          change ((d20.toNat % 128 * 256 + d21.toNat) * 256 + d22.toNat) * 32 + d23.toNat % 32 < _; rw [hP64]; omega)
    rw [nat_lor_mul_pow2 _ _ 5 (by change d23.toNat % 32 < 32; omega)] at hO3
    have hIdxEq : ((d20.toNat % 128 * 256 + d21.toNat) * 256 + d22.toNat) * Nat.pow 2 5 +
        d23.toNat % Nat.pow 2 5 = idx := by
      dsimp only [idx, specDigestIndex, List.drop, List.take, listGetD]
      rw [toNat_3 d20 d21 d22]
      change ((d20.toNat % 128 * 256 + d21.toNat) * 256 + d22.toNat) * 32 + d23.toNat % 32 =
        (d20.toNat * 65536 + d21.toNat * 256 + d22.toNat) % 8388608 * 32 + d23.toNat % 32
      omega
    rw [hIdxEq] at hO3; exact hO3
  -- Evaluate all 4 groups of 4 FORS indices
  have hG0 := eval_fors_group hLoad rfl (baseIdx := 0) (by decide)
  have hG1 := eval_fors_group hLoad rfl (baseIdx := 5) (by decide)
  have hG2 := eval_fors_group hLoad rfl (baseIdx := 10) (by decide)
  have hG3 := eval_fors_group hLoad rfl (baseIdx := 15) (by decide)
  let c0 := toNat [d0, d1, d2, d3, d4]
  let c1 := toNat [d5, d6, d7, d8, d9]
  let c2 := toNat [d10, d11, d12, d13, d14]
  let c3 := toNat [d15, d16, d17, d18, d19]
  have hC0Lt : c0 < Nat.pow 2 40 := by rw [← pow256_eq_pow2 5]; exact toNat_lt_pow256 [d0, d1, d2, d3, d4]
  have hC1Lt : c1 < Nat.pow 2 40 := by rw [← pow256_eq_pow2 5]; exact toNat_lt_pow256 [d5, d6, d7, d8, d9]
  have hC2Lt : c2 < Nat.pow 2 40 := by rw [← pow256_eq_pow2 5]; exact toNat_lt_pow256 [d10, d11, d12, d13, d14]
  have hC3Lt : c3 < Nat.pow 2 40 := by rw [← pow256_eq_pow2 5]; exact toNat_lt_pow256 [d15, d16, d17, d18, d19]
  let bits := toNat [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19]
  have hBitsSplit : bits = c0 * Nat.pow 2 120 + c1 * Nat.pow 2 80 + c2 * Nat.pow 2 40 + c3 := by
    have h1 := toNat_append [d0, d1, d2, d3, d4] [d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19]
    have h2 := toNat_append [d5, d6, d7, d8, d9] [d10, d11, d12, d13, d14, d15, d16, d17, d18, d19]
    have h3 := toNat_append [d10, d11, d12, d13, d14] [d15, d16, d17, d18, d19]
    dsimp only [bits, c0, c1, c2, c3]
    change toNat ([d0, d1, d2, d3, d4] ++ [d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19]) = _
    rw [h1]
    change toNat [d0, d1, d2, d3, d4] * Nat.pow 256 15 +
      toNat ([d5, d6, d7, d8, d9] ++ [d10, d11, d12, d13, d14, d15, d16, d17, d18, d19]) = _
    rw [h2]
    change toNat [d0, d1, d2, d3, d4] * Nat.pow 256 15 +
      (toNat [d5, d6, d7, d8, d9] * Nat.pow 256 10 +
        toNat ([d10, d11, d12, d13, d14] ++ [d15, d16, d17, d18, d19])) = _
    rw [h3]
    have hp15 : Nat.pow 256 15 = Nat.pow 2 120 := pow256_eq_pow2 15
    have hp10 : Nat.pow 256 10 = Nat.pow 2 80 := pow256_eq_pow2 10
    have hp5 : Nat.pow 256 5 = Nat.pow 2 40 := pow256_eq_pow2 5
    dsimp only [List.length]
    rw [hp15, hp10, hp5]; omega
  have hS0 : ∀ s, s ≤ 30 → (bits / Nat.pow 2 (120 + s)) % 1024 = (c0 / Nat.pow 2 s) % 1024 := by
    intro s hs
    have hEq : bits = 0 * Nat.pow 2 (120 + 40) + c0 * Nat.pow 2 120 + (c1 * Nat.pow 2 80 + c2 * Nat.pow 2 40 + c3) := by
      rw [hBitsSplit]; omega
    rw [hEq]
    have hLo120 : c1 * Nat.pow 2 80 + c2 * Nat.pow 2 40 + c3 < Nat.pow 2 120 := by
      have hP120 : Nat.pow 2 120 = Nat.pow 2 40 * Nat.pow 2 80 := nat_pow_add 2 40 80
      have hP80 : Nat.pow 2 80 = Nat.pow 2 40 * Nat.pow 2 40 := nat_pow_add 2 40 40
      have h1 : c2 * Nat.pow 2 40 + c3 < Nat.pow 2 80 := by
        rw [hP80]
        have hM : (c2 + 1) * Nat.pow 2 40 ≤ Nat.pow 2 40 * Nat.pow 2 40 := Nat.mul_le_mul_right _ hC2Lt
        rw [Nat.add_mul, Nat.one_mul] at hM; omega
      rw [hP120]
      have hM : (c1 + 1) * Nat.pow 2 80 ≤ Nat.pow 2 40 * Nat.pow 2 80 := Nat.mul_le_mul_right _ hC1Lt
      rw [Nat.add_mul, Nat.one_mul] at hM
      rw [Nat.add_assoc]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 _) hM
    exact slice10_of_chunk 0 c0 (c1 * Nat.pow 2 80 + c2 * Nat.pow 2 40 + c3) s 120 hLo120 hs
  have hS1 : ∀ s, s ≤ 30 → (bits / Nat.pow 2 (80 + s)) % 1024 = (c1 / Nat.pow 2 s) % 1024 := by
    intro s hs
    have hEq : bits = c0 * Nat.pow 2 (80 + 40) + c1 * Nat.pow 2 80 + (c2 * Nat.pow 2 40 + c3) := by
      have h120 : 80 + 40 = 120 := rfl
      rw [h120, hBitsSplit]; omega
    rw [hEq]
    have hLo80 : c2 * Nat.pow 2 40 + c3 < Nat.pow 2 80 := by
      have hP80 : Nat.pow 2 80 = Nat.pow 2 40 * Nat.pow 2 40 := nat_pow_add 2 40 40
      rw [hP80]
      have hM : (c2 + 1) * Nat.pow 2 40 ≤ Nat.pow 2 40 * Nat.pow 2 40 := Nat.mul_le_mul_right _ hC2Lt
      rw [Nat.add_mul, Nat.one_mul] at hM; omega
    exact slice10_of_chunk c0 c1 (c2 * Nat.pow 2 40 + c3) s 80 hLo80 hs
  have hS2 : ∀ s, s ≤ 30 → (bits / Nat.pow 2 (40 + s)) % 1024 = (c2 / Nat.pow 2 s) % 1024 := by
    intro s hs
    have hEq : bits = (c0 * Nat.pow 2 40 + c1) * Nat.pow 2 (40 + 40) + c2 * Nat.pow 2 40 + c3 := by
      rw [hBitsSplit, Nat.add_mul]
      have : Nat.pow 2 40 * Nat.pow 2 (40 + 40) = Nat.pow 2 120 := (nat_pow_add 2 40 80).symm
      rw [Nat.mul_assoc, this]
    rw [hEq]
    exact slice10_of_chunk (c0 * Nat.pow 2 40 + c1) c2 c3 s 40 hC3Lt hs
  have hS3 : ∀ s, s ≤ 30 → (bits / Nat.pow 2 (0 + s)) % 1024 = (c3 / Nat.pow 2 s) % 1024 := by
    intro s hs
    have hEq : bits = (c0 * Nat.pow 2 80 + c1 * Nat.pow 2 40 + c2) * Nat.pow 2 (0 + 40) + c3 * Nat.pow 2 0 + 0 := by
      rw [hBitsSplit, Nat.add_mul, Nat.add_mul]
      have h1 : Nat.pow 2 80 * Nat.pow 2 (0 + 40) = Nat.pow 2 120 := (nat_pow_add 2 80 40).symm
      have h2 : Nat.pow 2 40 * Nat.pow 2 (0 + 40) = Nat.pow 2 80 := (nat_pow_add 2 40 40).symm
      have h040 : 0 + 40 = 40 := rfl
      have hP0 : Nat.pow 2 0 = 1 := rfl
      rw [Nat.mul_assoc, h1, Nat.mul_assoc, h2, h040, hP0, Nat.mul_one, Nat.add_zero]
    rw [hEq]
    exact slice10_of_chunk (c0 * Nat.pow 2 80 + c1 * Nat.pow 2 40 + c2) c3 0 s 0 (by decide) hs
  have hForsList : indices =
      [ (c0 / Nat.pow 2 30) % 1024, (c0 / Nat.pow 2 20) % 1024, (c0 / Nat.pow 2 10) % 1024, c0 % 1024,
        (c1 / Nat.pow 2 30) % 1024, (c1 / Nat.pow 2 20) % 1024, (c1 / Nat.pow 2 10) % 1024, c1 % 1024,
        (c2 / Nat.pow 2 30) % 1024, (c2 / Nat.pow 2 20) % 1024, (c2 / Nat.pow 2 10) % 1024, c2 % 1024,
        (c3 / Nat.pow 2 30) % 1024, (c3 / Nat.pow 2 20) % 1024, (c3 / Nat.pow 2 10) % 1024, c3 % 1024 ] := by
    dsimp only [indices, specDigestForsIndices, K, A, List.take, List.range, List.range.loop, List.map]
    change [ (bits / Nat.pow 2 (120 + 30)) % 1024, (bits / Nat.pow 2 (120 + 20)) % 1024,
             (bits / Nat.pow 2 (120 + 10)) % 1024, (bits / Nat.pow 2 (120 + 0)) % 1024,
             (bits / Nat.pow 2 (80 + 30)) % 1024,  (bits / Nat.pow 2 (80 + 20)) % 1024,
             (bits / Nat.pow 2 (80 + 10)) % 1024,  (bits / Nat.pow 2 (80 + 0)) % 1024,
             (bits / Nat.pow 2 (40 + 30)) % 1024,  (bits / Nat.pow 2 (40 + 20)) % 1024,
             (bits / Nat.pow 2 (40 + 10)) % 1024,  (bits / Nat.pow 2 (40 + 0)) % 1024,
             (bits / Nat.pow 2 (0 + 30)) % 1024,   (bits / Nat.pow 2 (0 + 20)) % 1024,
             (bits / Nat.pow 2 (0 + 10)) % 1024,   (bits / Nat.pow 2 (0 + 0)) % 1024 ] = _
    rw [hS0 30 (by decide), hS0 20 (by decide), hS0 10 (by decide), hS0 0 (by decide),
        hS1 30 (by decide), hS1 20 (by decide), hS1 10 (by decide), hS1 0 (by decide),
        hS2 30 (by decide), hS2 20 (by decide), hS2 10 (by decide), hS2 0 (by decide),
        hS3 30 (by decide), hS3 20 (by decide), hS3 10 (by decide), hS3 0 (by decide)]
    have hd1 : ∀ x : Nat, x / Nat.pow 2 0 = x := fun x => Nat.div_one x
    rw [hd1 c0, hd1 c1, hd1 c2, hd1 c3]
  have hCons := evalSymValsV2From_cons args0 base
  have hEvFors : (SymValV2.array digestForsElems).evalFrom args0 base = some (usizesVal indices) := by
    rw [SymValV2.evalFrom_array, hForsList]
    have hL : evalSymValsV2From args0 base digestForsElems =
        some ([ usizeVal ((c0 / Nat.pow 2 30) % 1024), usizeVal ((c0 / Nat.pow 2 20) % 1024),
                usizeVal ((c0 / Nat.pow 2 10) % 1024), usizeVal (c0 % 1024),
                usizeVal ((c1 / Nat.pow 2 30) % 1024), usizeVal ((c1 / Nat.pow 2 20) % 1024),
                usizeVal ((c1 / Nat.pow 2 10) % 1024), usizeVal (c1 % 1024),
                usizeVal ((c2 / Nat.pow 2 30) % 1024), usizeVal ((c2 / Nat.pow 2 20) % 1024),
                usizeVal ((c2 / Nat.pow 2 10) % 1024), usizeVal (c2 % 1024),
                usizeVal ((c3 / Nat.pow 2 30) % 1024), usizeVal ((c3 / Nat.pow 2 20) % 1024),
                usizeVal ((c3 / Nat.pow 2 10) % 1024), usizeVal (c3 % 1024) ]) :=
      hCons _ _ _ _ hG0.1 (hCons _ _ _ _ hG0.2.1 (hCons _ _ _ _ hG0.2.2.1 (hCons _ _ _ _ hG0.2.2.2
      (hCons _ _ _ _ hG1.1 (hCons _ _ _ _ hG1.2.1 (hCons _ _ _ _ hG1.2.2.1 (hCons _ _ _ _ hG1.2.2.2
      (hCons _ _ _ _ hG2.1 (hCons _ _ _ _ hG2.2.1 (hCons _ _ _ _ hG2.2.2.1 (hCons _ _ _ _ hG2.2.2.2
      (hCons _ _ _ _ hG3.1 (hCons _ _ _ _ hG3.2.1 (hCons _ _ _ _ hG3.2.2.1 (hCons _ _ _ _ hG3.2.2.2
        rfl)))))))))))))))
    rw [hL]; rfl
  have hRetEv : digestRetSv.evalFrom args0 base = some (.tuple [usizeVal idx, usizesVal indices]) := by
    rw [SymValV2.evalFrom_structVal,
        hCons _ _ _ _ hEvIdx (hCons _ _ _ _ hEvFors (evalSymValsV2From_nil _ _))]
  have hForsLen : indices.length = 16 := by rw [hForsList]; rfl
  have hRefsRet : refsValidInMem base Captured.ty_0 (.tuple [usizeVal idx, usizesVal indices]) = true := by
    have hR := refsValidInMem_usizesVal base indices; rw [hForsLen] at hR
    change (true && (refsValidInMem base (.array tyUsize 16) (usizesVal indices) && true)) = true
    rw [hR]; rfl
  have hSpansRet : spansPairwiseDisjoint (valueAccessSpans base Captured.ty_0 (.tuple [usizeVal idx, usizesVal indices])) = true := by
    have hS := valueAccessSpans_usizesVal base indices; rw [hForsLen] at hS
    unfold valueAccessSpans
    have hN : (!tyHasNestedHeapHandleV2 Captured.ty_0) = true := rfl
    rw [hN, ite_bool_true rfl]
    unfold valueAccessSpans at hS
    have hN2 : (!tyHasNestedHeapHandleV2 (.array tyUsize 16)) = true := rfl
    rw [hN2, ite_bool_true rfl] at hS
    change spansPairwiseDisjoint ([] ++ (refAccessSpans (.array tyUsize 16) (usizesVal indices) ++ [])) = true
    rw [hS]; rfl
  exact ⟨symObsCheckEntry_sound hMatch hRefs0 digest_obs_ok, base,
         .tuple [usizeVal idx, usizesVal indices], rfl, hRetEv, hRefsRet, hSpansRet,
         by rw [extractCallerMemory_entry cm hValid.1]⟩

/-! ## Top-Level Unit Verification Theorem -/

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro defId body hGet
    cases defId with
    | zero =>
      cases hGet
      exact bodyVerifiedV2_of_wf rfl digest_admitted fun q hV =>
        let ⟨_, _, _, _, _, _, hWf, _⟩ := digest_fields_verified q hV; hWf
    | succ _ => cases hGet
  · refine ⟨0, Captured.body_0, rfl, rfl, fun q hV => ?_⟩
    let ⟨dPtr, d, hA, hArr, hIdx, hFors, _, hRet⟩ := digest_fields_verified q hV
    exact ⟨dPtr, d, hA, hArr, hIdx, hFors, hRet⟩

end Proof

end
