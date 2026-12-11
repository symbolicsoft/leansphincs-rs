module
prelude
public import Expected
import Proof.Common

public section

/-!
# Proof: Public Key Serialization & Hash Primitives (`units/keys`)

Proves total correctness, memory safety, strict memory framing (`untouchedOutside`),
and exact functional equivalence to `Spec.Model` for all 6 functions:
- `verify::read_hash` (`Captured.body_0`)
- `verify::write_hash` (`Captured.body_1`)
- `verify::concat_hashes` (`Captured.body_2`)
- `verify::hashes_eq` (`Captured.body_3`)
- `verify::VerifyingKey::from_bytes` (`Captured.body_4`)
- `verify::VerifyingKey::to_bytes` (`Captured.body_5`)
-/

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Spec.Model
open Anneal.InitLemmas Anneal.MirWp Anneal.MirSymExec.V2 Anneal.LoopInvV2 Anneal.CallSummaryV2 Anneal.SccSharding
open Proof.Common

/-! ## Pure Helpers for `hashes_eq`, `from_bytes`, `read_hash`, `write_hash` -/

private theorem u8_or_eq_zero (x y : UInt8) :
    ((x ||| y) == 0) = ((x == 0) && (y == 0)) := by
  have hToNat : (x ||| y).toNat = Nat.lor x.toNat y.toNat := BitVec.toNat_or x.toBitVec y.toBitVec
  cases hx : (x == 0) with
  | true =>
    have hX0 : x = 0 := beq_iff_eq.mp hx
    subst hX0
    have hOr : (0 : UInt8) ||| y = y := by
      apply uint8_eq_of_toNat_eq
      change Nat.lor 0 y.toNat = y.toNat
      exact Anneal.NatBitwise.lor_zero_left y.toNat
    rw [hOr]; rfl
  | false =>
    cases hxy : ((x ||| y) == 0) with
    | false => rfl
    | true =>
      have hZ : (x ||| y).toNat = 0 := congrArg UInt8.toNat (beq_iff_eq.mp hxy)
      rw [hToNat] at hZ
      have hX0 : x.toNat = 0 := by
        apply Anneal.NatBitwise.eq_of_testBit_eq
        intro i
        have hT := congrArg (fun n => n.testBit i) hZ
        rw [Anneal.NatBitwise.testBit_lor, Anneal.NatBitwise.zero_testBit] at hT
        cases hxi : x.toNat.testBit i with
        | false => exact (Anneal.NatBitwise.zero_testBit i).symm
        | true => rw [hxi] at hT; cases hT
      have hXEq : x = 0 := uint8_eq_of_toNat_eq hX0
      subst hXEq; rw [beq_self_eq_true] at hx; cases hx

private theorem u8_xor_eq_zero (x y : UInt8) :
    ((x ^^^ y) == 0) = (x == y) := by
  cases h : (x == y) with
  | true =>
    have hEq : x = y := beq_iff_eq.mp h
    subst hEq
    have hZ : x ^^^ x = 0 := by
      apply uint8_eq_of_toNat_eq
      change Nat.xor x.toNat x.toNat = 0
      exact Anneal.NatBitwise.xor_self x.toNat
    rw [hZ]; rfl
  | false =>
    cases hx : ((x ^^^ y) == 0) with
    | false => rfl
    | true =>
      have hZ : Nat.xor x.toNat y.toNat = 0 := by
        have h0 := congrArg UInt8.toNat (beq_iff_eq.mp hx)
        have h1 : (x ^^^ y).toNat = Nat.xor x.toNat y.toNat := BitVec.toNat_xor x.toBitVec y.toBitVec
        rw [← h1]; exact h0
      have hEqNat : x.toNat = y.toNat := by
        apply Anneal.NatBitwise.eq_of_testBit_eq
        intro i
        have hT := congrArg (fun n => n.testBit i) hZ
        rw [Anneal.NatBitwise.testBit_xor, Anneal.NatBitwise.zero_testBit] at hT
        cases hx' : x.toNat.testBit i <;> cases hy' : y.toNat.testBit i <;> rw [hx', hy'] at hT <;> cases hT <;> rfl
      have hEq : x = y := uint8_eq_of_toNat_eq hEqNat
      subst hEq; rw [beq_self_eq_true] at h; cases h

private theorem bytesVal_append (xs ys : List UInt8) :
    (xs ++ ys).map byteVal = xs.map byteVal ++ ys.map byteVal := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg (List.cons _) ih

private theorem checkValV2_byteArray_inv {n : Nat} {v : Val}
    (h : checkValV2 v (.array tyU8 n) = true) :
    ∃ bs : List UInt8, bs.length = n ∧ v = bytesVal bs := by
  cases v with
  | array vs =>
    rw [checkValV2_array_eq] at h
    have hP := (Bool.and_eq_true _ _).mp h
    have hLen : vs.length = n := Nat.eq_of_beq_eq_true hP.1
    have hRec : ∀ xs : List Val, checkValUniformV2 (fun x => checkValV2 x tyU8) xs = true →
        ∃ bs : List UInt8, bs.length = xs.length ∧ xs = bs.map byteVal := by
      intro xs
      induction xs with
      | nil => intro _; exact ⟨[], rfl, rfl⟩
      | cons x xr ih =>
        intro hx
        have hp := (Bool.and_eq_true _ _).mp hx
        let ⟨bits, hEq, hLt, _⟩ := checkValV2_uint_inv hp.1
        let ⟨bs, hBL, hBMap⟩ := ih hp.2
        let b : UInt8 := UInt8.ofNat bits.toNat
        have hBVal : x = byteVal b := by
          rw [hEq]; dsimp only [byteVal]
          apply congrArg Val.scalar; apply congrArg (ScalarVal.mk .i8 false)
          apply bitVec_eq_of_toNat_eq
          have hBToNat : b.toNat = bits.toNat := by
            change bits.toNat % 256 = bits.toNat
            exact Nat.mod_eq_of_lt hLt
          rw [hBToNat, bv_toNat_ofNat_of_lt (Nat.lt_trans hLt (by decide))]
        exact ⟨b :: bs, by dsimp only [List.length]; rw [hBL], by dsimp only [List.map]; rw [hBVal, hBMap]⟩
    let ⟨bs, hBL, hBMap⟩ := hRec vs hP.2
    exact ⟨bs, by rw [hBL, hLen], by dsimp only [bytesVal]; rw [hBMap]⟩
  | boxPtr _ ov => cases ov <;> cases h
  | optionVal ov => cases ov <;> cases h
  | _ => cases h

private theorem list_eq_18 (xs : List UInt8) (hLen : xs.length = 18) :
    xs = [listGetD xs 0 0, listGetD xs 1 0, listGetD xs 2 0, listGetD xs 3 0,
          listGetD xs 4 0, listGetD xs 5 0, listGetD xs 6 0, listGetD xs 7 0,
          listGetD xs 8 0, listGetD xs 9 0, listGetD xs 10 0, listGetD xs 11 0,
          listGetD xs 12 0, listGetD xs 13 0, listGetD xs 14 0, listGetD xs 15 0,
          listGetD xs 16 0, listGetD xs 17 0] := by
  apply list_eq_of_len_getD 0 _ _ (by rw [hLen]; rfl)
  intro i hi; rw [hLen] at hi
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i => omega

private theorem list_take_18_eq (pk : List UInt8) (hLen : pk.length = 36) :
    pk.take 18 = [listGetD pk 0 0, listGetD pk 1 0, listGetD pk 2 0, listGetD pk 3 0,
                  listGetD pk 4 0, listGetD pk 5 0, listGetD pk 6 0, listGetD pk 7 0,
                  listGetD pk 8 0, listGetD pk 9 0, listGetD pk 10 0, listGetD pk 11 0,
                  listGetD pk 12 0, listGetD pk 13 0, listGetD pk 14 0, listGetD pk 15 0,
                  listGetD pk 16 0, listGetD pk 17 0] := by
  have hTLen : (pk.take 18).length = 18 := by
    have h := list_drop_take_len 0 18 pk (by rw [Nat.zero_add, hLen]; decide); exact h
  have hGetTake : ∀ (xs : List UInt8) (n i : Nat), i < n → listGetD (xs.take n) i 0 = listGetD xs i 0 := by
    intro xs; induction xs with
    | nil => intro n i _; cases n <;> cases i <;> rfl
    | cons _ _ ih =>
      intro n i hi
      cases n with | zero => cases hi | succ m =>
      cases i with | zero => rfl | succ j => exact ih m j (Nat.lt_of_succ_lt_succ hi)
  apply list_eq_of_len_getD 0 _ _ (by rw [hTLen]; rfl)
  intro i hi; rw [hTLen] at hi
  rw [hGetTake pk 18 i hi]
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i => omega

private theorem list_drop_18_eq (pk : List UInt8) (hLen : pk.length = 36) :
    pk.drop 18 = [listGetD pk 18 0, listGetD pk 19 0, listGetD pk 20 0, listGetD pk 21 0,
                  listGetD pk 22 0, listGetD pk 23 0, listGetD pk 24 0, listGetD pk 25 0,
                  listGetD pk 26 0, listGetD pk 27 0, listGetD pk 28 0, listGetD pk 29 0,
                  listGetD pk 30 0, listGetD pk 31 0, listGetD pk 32 0, listGetD pk 33 0,
                  listGetD pk 34 0, listGetD pk 35 0] := by
  have hDLen : (pk.drop 18).length = 18 := by
    have hD : ∀ (xs : List UInt8) (k : Nat), (xs.drop k).length = xs.length - k := by
      intro xs; induction xs with
      | nil => intro k; cases k with | zero => rfl | succ _ => change 0 = 0 - _; omega
      | cons _ rest ih =>
        intro k; cases k with
        | zero => rfl
        | succ m => change (rest.drop m).length = (rest.length + 1) - (m + 1); rw [ih m]; omega
    rw [hD, hLen]
  have hGetDrop : ∀ (xs : List UInt8) (k i : Nat), listGetD (xs.drop k) i 0 = listGetD xs (k + i) 0 := by
    intro xs; induction xs with
    | nil => intro k i; cases k with | zero => rfl | succ m => change listGetD [] i 0 = listGetD [] (m + 1 + i) 0; cases i <;> rfl
    | cons _ rest ih =>
      intro k i
      cases k with
      | zero => rw [Nat.zero_add]; rfl
      | succ m =>
        have h1 : m + 1 + i = (m + i) + 1 := by omega
        rw [h1]; exact ih m i
  apply list_eq_of_len_getD 0 _ _ (by rw [hDLen]; rfl)
  intro i hi; rw [hDLen] at hi
  rw [hGetDrop pk 18 i]
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i => omega

private theorem list_drop_take_18_eq (bs : List UInt8) (off : Nat) (hBnd : off + 18 ≤ bs.length) :
    (bs.drop off).take 18 =
      [listGetD bs off 0, listGetD bs (off + 1) 0, listGetD bs (off + 2) 0, listGetD bs (off + 3) 0,
       listGetD bs (off + 4) 0, listGetD bs (off + 5) 0, listGetD bs (off + 6) 0, listGetD bs (off + 7) 0,
       listGetD bs (off + 8) 0, listGetD bs (off + 9) 0, listGetD bs (off + 10) 0, listGetD bs (off + 11) 0,
       listGetD bs (off + 12) 0, listGetD bs (off + 13) 0, listGetD bs (off + 14) 0, listGetD bs (off + 15) 0,
       listGetD bs (off + 16) 0, listGetD bs (off + 17) 0] := by
  have hLen : ((bs.drop off).take 18).length = 18 := list_drop_take_len off 18 bs hBnd
  have hGetTake : ∀ (xs : List UInt8) (n i : Nat), i < n → listGetD (xs.take n) i 0 = listGetD xs i 0 := by
    intro xs; induction xs with
    | nil => intro n i _; cases n <;> cases i <;> rfl
    | cons _ _ ih =>
      intro n i hi
      cases n with | zero => cases hi | succ m =>
      cases i with | zero => rfl | succ j => exact ih m j (Nat.lt_of_succ_lt_succ hi)
  have hGetDrop : ∀ (xs : List UInt8) (k i : Nat), listGetD (xs.drop k) i 0 = listGetD xs (k + i) 0 := by
    intro xs; induction xs with
    | nil => intro k i; cases k with | zero => rfl | succ m => change listGetD [] i 0 = listGetD [] (m + 1 + i) 0; cases i <;> rfl
    | cons _ rest ih =>
      intro k i
      cases k with
      | zero => rw [Nat.zero_add]; rfl
      | succ m =>
        have h1 : m + 1 + i = (m + i) + 1 := by omega
        rw [h1]; exact ih m i
  apply list_eq_of_len_getD 0 _ _ (by rw [hLen]; rfl)
  intro i hi; rw [hLen] at hi
  rw [hGetTake _ 18 i hi, hGetDrop bs off i]
  cases i with | zero => rw [Nat.add_zero]; rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i => omega

/-! ## Body 2: `verify::concat_hashes` -/

private abbrev hashPairArgTys : List MirTy := [.array tyU8 18, .array tyU8 18]

private abbrev concatRetSv : SymValV2 :=
  .array (((List.range 18).map fun k => .projIndex 18 k (.arg 0)) ++
          ((List.range 18).map fun k => .projIndex 18 k (.arg 1)))

private abbrev concatRetCuts : SymCutConfigV2 := { cutSites := [(0, 219)] }

set_option maxRecDepth 4096 in
private theorem concat_admitted :
    BodyStaticAdmittedV2 Captured.program Captured.body_2 = true := rfl

set_option maxRecDepth 4096 in
private theorem concat_call_admitted :
    bodyCallAdmittedV2 Captured.body_2 = true := rfl

set_option maxRecDepth 4096 in
private theorem concat_clean_leaf :
    bodyIsCleanLeafV2 Captured.body_2 = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem concat_cut_summary :
    symCutSummary (symObsCheckValOnly hashPairArgTys)
      (symExecTreeV2 Captured.body_2 concatRetCuts 230 (initSymFrameV2 2 Captured.body_2) []) =
      some (0, 2, 0, 219, true, true,
        .val concatRetSv :: .val (.arg 0) :: .val (.arg 1) :: List.replicate 72 .dead) := rfl

private theorem concat_ret_eval {base : MemoryState} {left right : List UInt8}
    (hL : left.length = 18) (hR : right.length = 18) :
    concatRetSv.evalFrom [bytesVal left, bytesVal right] base = some (bytesVal (left ++ right)) := by
  have hA0 : (SymValV2.arg 0).evalFrom [bytesVal left, bytesVal right] base = some (bytesVal left) := by
    rw [SymValV2.evalFrom_arg]; rfl
  have hA1 : (SymValV2.arg 1).evalFrom [bytesVal left, bytesVal right] base = some (bytesVal right) := by
    rw [SymValV2.evalFrom_arg]; rfl
  have hP0 : ∀ k, k < 18 →
      (SymValV2.projIndex 18 k (.arg 0)).evalFrom [bytesVal left, bytesVal right] base =
        some (byteVal (listGetD left k 0)) := fun k hk => eval_projIndex_bytesVal hA0 hL hk
  have hP1 : ∀ k, k < 18 →
      (SymValV2.projIndex 18 k (.arg 1)).evalFrom [bytesVal left, bytesVal right] base =
        some (byteVal (listGetD right k 0)) := fun k hk => eval_projIndex_bytesVal hA1 hR hk
  have hCons := evalSymValsV2From_cons [bytesVal left, bytesVal right] base
  have hNil : evalSymValsV2From [bytesVal left, bytesVal right] base [] = some [] := rfl
  rw [SymValV2.evalFrom_array]
  have hAll :=
    hCons _ _ _ _ (hP0 0 (by decide)) (hCons _ _ _ _ (hP0 1 (by decide))
    (hCons _ _ _ _ (hP0 2 (by decide)) (hCons _ _ _ _ (hP0 3 (by decide))
    (hCons _ _ _ _ (hP0 4 (by decide)) (hCons _ _ _ _ (hP0 5 (by decide))
    (hCons _ _ _ _ (hP0 6 (by decide)) (hCons _ _ _ _ (hP0 7 (by decide))
    (hCons _ _ _ _ (hP0 8 (by decide)) (hCons _ _ _ _ (hP0 9 (by decide))
    (hCons _ _ _ _ (hP0 10 (by decide)) (hCons _ _ _ _ (hP0 11 (by decide))
    (hCons _ _ _ _ (hP0 12 (by decide)) (hCons _ _ _ _ (hP0 13 (by decide))
    (hCons _ _ _ _ (hP0 14 (by decide)) (hCons _ _ _ _ (hP0 15 (by decide))
    (hCons _ _ _ _ (hP0 16 (by decide)) (hCons _ _ _ _ (hP0 17 (by decide))
    (hCons _ _ _ _ (hP1 0 (by decide)) (hCons _ _ _ _ (hP1 1 (by decide))
    (hCons _ _ _ _ (hP1 2 (by decide)) (hCons _ _ _ _ (hP1 3 (by decide))
    (hCons _ _ _ _ (hP1 4 (by decide)) (hCons _ _ _ _ (hP1 5 (by decide))
    (hCons _ _ _ _ (hP1 6 (by decide)) (hCons _ _ _ _ (hP1 7 (by decide))
    (hCons _ _ _ _ (hP1 8 (by decide)) (hCons _ _ _ _ (hP1 9 (by decide))
    (hCons _ _ _ _ (hP1 10 (by decide)) (hCons _ _ _ _ (hP1 11 (by decide))
    (hCons _ _ _ _ (hP1 12 (by decide)) (hCons _ _ _ _ (hP1 13 (by decide))
    (hCons _ _ _ _ (hP1 14 (by decide)) (hCons _ _ _ _ (hP1 15 (by decide))
    (hCons _ _ _ _ (hP1 16 (by decide)) (hCons _ _ _ _ (hP1 17 (by decide)) hNil)))))))))))))))))))))))))))))))))))
  have hElems : ((List.range 18).map fun k => SymValV2.projIndex 18 k (.arg 0)) ++
      ((List.range 18).map fun k => SymValV2.projIndex 18 k (.arg 1)) =
      [.projIndex 18 0 (.arg 0), .projIndex 18 1 (.arg 0), .projIndex 18 2 (.arg 0),
       .projIndex 18 3 (.arg 0), .projIndex 18 4 (.arg 0), .projIndex 18 5 (.arg 0),
       .projIndex 18 6 (.arg 0), .projIndex 18 7 (.arg 0), .projIndex 18 8 (.arg 0),
       .projIndex 18 9 (.arg 0), .projIndex 18 10 (.arg 0), .projIndex 18 11 (.arg 0),
       .projIndex 18 12 (.arg 0), .projIndex 18 13 (.arg 0), .projIndex 18 14 (.arg 0),
       .projIndex 18 15 (.arg 0), .projIndex 18 16 (.arg 0), .projIndex 18 17 (.arg 0),
       .projIndex 18 0 (.arg 1), .projIndex 18 1 (.arg 1), .projIndex 18 2 (.arg 1),
       .projIndex 18 3 (.arg 1), .projIndex 18 4 (.arg 1), .projIndex 18 5 (.arg 1),
       .projIndex 18 6 (.arg 1), .projIndex 18 7 (.arg 1), .projIndex 18 8 (.arg 1),
       .projIndex 18 9 (.arg 1), .projIndex 18 10 (.arg 1), .projIndex 18 11 (.arg 1),
       .projIndex 18 12 (.arg 1), .projIndex 18 13 (.arg 1), .projIndex 18 14 (.arg 1),
       .projIndex 18 15 (.arg 1), .projIndex 18 16 (.arg 1), .projIndex 18 17 (.arg 1)] := rfl
  rw [hElems, hAll]
  congr 1
  dsimp only [bytesVal]
  rw [list_eq_18 left hL, list_eq_18 right hR]
  rfl

set_option maxRecDepth 4096 in
private theorem concat_wp_at_ret {p : Program} {cm : CallerMemory} {base : MemoryState}
    {left right : List UInt8}
    (hBody : Trusted.MirSemantics.getElem? p.bodies 2 = some Captured.body_2)
    (hCM : validCallerMemory cm = true)
    (hBaseScope : memInCallerScope cm base)
    (hL : left.length = 18) (hR : right.length = 18) :
    let args : List Val := [bytesVal left, bytesVal right]
    let expected := bytesVal (left ++ right)
    ∃ fuel, wpReachV2 p
      (fun st => ∃ ls, st = stateV2 (frameV2 2 0 219 ls) cm base ∧
        Trusted.MirSemantics.getElem? ls 0 = some (.immediate (some expected)) ∧
        deallocateFrameLocalsV2 base ls = .ok base)
      fuel
      (stateV2 (frameV2 2 0 0 (initLocalsLoop Captured.body_2 args 0 Captured.body_2.locals)) cm base) := by
  intro args expected
  have hChkL : checkValV2 (bytesVal left) (.array tyU8 18) = true := by
    have hC := checkValV2_bytesVal left; rw [hL] at hC; exact hC
  have hChkR : checkValV2 (bytesVal right) (.array tyU8 18) = true := by
    have hC := checkValV2_bytesVal right; rw [hR] at hC; exact hC
  have hMatch : checkArgsMatchV2 args hashPairArgTys = true := by
    dsimp only [checkArgsMatchV2, args, hashPairArgTys]; rw [hChkL, hChkR]; rfl
  have hArgLen : ∀ k, k < Captured.body_2.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? args k = some v := by
    intro k hk
    cases k with
    | zero => exact ⟨_, rfl⟩
    | succ k1 =>
      cases k1 with
      | zero => exact ⟨_, rfl⟩
      | succ k2 => exact False.elim (Nat.not_lt_zero k2 (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))
  let ⟨fr, obs, hTree, hDef, hBlk, hStmt, hMem, hObsChk, hLocs⟩ := symCutSummary_sound concat_cut_summary
  have hObs : symObligationsHoldV2From args base obs :=
    symObsCheckValOnly_sound hMatch hObsChk
  have hRetEv : concatRetSv.evalFrom args base = some expected := concat_ret_eval hL hR
  have hSl0 : (SymSlotV2.val concatRetSv).concretizeFrom args base = some (.immediate (some expected)) := by
    dsimp only [SymSlotV2.concretizeFrom]; rw [hRetEv]
  have hSl1 : (SymSlotV2.val (.arg 0)).concretizeFrom args base = some (.immediate (some (bytesVal left))) := by
    dsimp only [SymSlotV2.concretizeFrom]; rw [SymValV2.evalFrom_arg]; rfl
  have hSl2 : (SymSlotV2.val (.arg 1)).concretizeFrom args base = some (.immediate (some (bytesVal right))) := by
    dsimp only [SymSlotV2.concretizeFrom]; rw [SymValV2.evalFrom_arg]; rfl
  have hConcEnd : concretizeLocalsV2From args base fr.locals =
      some (.immediate (some expected) :: .immediate (some (bytesVal left)) ::
            .immediate (some (bytesVal right)) :: List.replicate 72 .dead) := by
    unfold concretizeLocalsV2From
    rw [binTreeToListMapOpt_eq_listMapOpt, hLocs]
    exact listMapOpt_symSlot_cons _ _ _ _ hSl0
      (listMapOpt_symSlot_cons _ _ _ _ hSl1
        (listMapOpt_symSlot_cons _ _ _ _ hSl2
          (listMapOpt_symSlot_replicate_dead args base 72)))
  have hConc : fr.concretizeFrom args base =
      some (frameV2 2 0 219
        (.immediate (some expected) :: .immediate (some (bytesVal left)) ::
         .immediate (some (bytesVal right)) :: List.replicate 72 .dead)) := by
    dsimp only [SymFrameV2.concretizeFrom]
    rw [hConcEnd, hDef, hBlk, hStmt]
  have hMemEv : fr.mem.evalFrom args base = some base := by rw [hMem]; rfl
  let stop : State → Prop := fun st => ∃ ls, st = stateV2 (frameV2 2 0 219 ls) cm base ∧
    Trusted.MirSemantics.getElem? ls 0 = some (.immediate (some expected)) ∧
    deallocateFrameLocalsV2 base ls = .ok base
  have hConc0 := initSymFrameV2_concretizeFrom (defId := 2) (body := Captured.body_2) (base := base) hArgLen
  have hWp := symExecTreeV2WithTrees_wpUntilOkV2
    (p := p) (body := Captured.body_2) (q := ⟨args, cm⟩) (base := base)
    (cuts := concatRetCuts) (stop := stop) (post := fun _ => False)
    (onCutBlock := fun _ fr' m' => ∃ ls, fr' = frameV2 2 0 219 ls ∧ m' = base ∧
      Trusted.MirSemantics.getElem? ls 0 = some (.immediate (some expected)) ∧
      deallocateFrameLocalsV2 base ls = .ok base)
    (onCutCall := fun _ _ _ _ _ _ => False)
    hCM hBaseScope
    (fun _ fr' m' ⟨ls, hF, hM, hL0, hD⟩ => ⟨0, wpUntilV2_stop ⟨ls, by rw [hF, hM], hL0, hD⟩⟩)
    (fun _ _ _ _ _ _ h => False.elim h)
    hBody rfl (initSymFrameV2_locals_wf 2 Captured.body_2) hConc0 hTree
    ⟨hObs, base, _, hMemEv, hConc, _, rfl, rfl, rfl, deallocateFrameLocalsV2_of_concretize hConcEnd⟩
  exact hWp

set_option maxRecDepth 4096 in
private theorem concat_verified (q : Query) (hValid : ValidEntryArgsV2 Captured.body_2 q) :
    ∃ (left right : List UInt8),
      q.args = [bytesVal left, bytesVal right] ∧
      left.length = N ∧ right.length = N ∧
      WellFormedV2 (entryProgForBody Captured.program 2) q ∧
      returnsExact Captured.program 2 q ⟨bytesVal (left ++ right), q.callerMem⟩ := by
  have hArgTys : (Captured.body_2.locals.drop 1).take Captured.body_2.argumentCount = hashPairArgTys := rfl
  have hMatch : checkArgsMatchV2 q.args hashPairArgTys = true := by rw [← hArgTys]; exact hValid.2.1
  rcases q with ⟨args, cm⟩
  cases args with | nil => cases hMatch | cons a0 r1 =>
  have hP0 := (Bool.and_eq_true _ _).mp hMatch
  cases r1 with | nil => cases hP0.2 | cons a1 r2 =>
  have hP1 := (Bool.and_eq_true _ _).mp hP0.2
  cases r2 with | cons _ _ => cases hP1.2 | nil =>
  let ⟨left, hL, hEqL⟩ := checkValV2_byteArray_inv hP0.1
  let ⟨right, hR, hEqR⟩ := checkValV2_byteArray_inv hP1.1
  subst hEqL; subst hEqR
  refine ⟨left, right, rfl, hL, hR, ?_⟩
  let ctx : BodyCtx := ⟨Captured.program, 2, Captured.body_2⟩
  have hInit := ctx.initStateV2_ok_frameV2 rfl concat_admitted hValid rfl
  let base := entryMemoryWithCaller cm
  let expected := bytesVal (left ++ right)
  have hAppLen : (left ++ right).length = 36 := by
    have hAL : ∀ (x y : List UInt8), (x ++ y).length = x.length + y.length := by
      intro x y; induction x with
      | nil => exact (Nat.zero_add _).symm
      | cons _ _ ih => change (_ ++ y).length + 1 = (_ + 1) + y.length; omega
    rw [hAL, hL, hR]
  let ⟨_, hWp⟩ := concat_wp_at_ret (p := entryProgForBody Captured.program 2) (cm := cm) (base := base)
    rfl hValid.1 (memInCallerScope_entry cm) hL hR
  have hRuns : RunsV2 (entryProgForBody Captured.program 2) (fun o => o = .returned ⟨expected, cm⟩)
      (stateV2 (frameV2 2 0 0 (initLocalsLoop Captured.body_2 [bytesVal left, bytesVal right] 0 Captured.body_2.locals)) cm base) := by
    refine wpUntilV2_to_runsV2 ⟨_, wpUntilV2_mono (fun _ h => h) (fun _ h => False.elim h) (fun _ h => h) hWp⟩ ?_
    intro st ⟨ls, hS, hLs0, _⟩
    rw [hS]
    have hRef : refsValidInMem base (.array tyU8 36) expected = true := by
      have h := refsValidInMem_bytesVal base (left ++ right); rw [hAppLen] at h; exact h
    have hSp : valueAccessSpans base (.array tyU8 36) expected = [] := by
      have h := valueAccessSpans_bytesVal base (left ++ right); rw [hAppLen] at h; exact h
    exact runsV2_done (evalStepV2_return_entry_any hValid.1 rfl rfl rfl rfl rfl rfl rfl hLs0 hRef (by rw [hSp]; rfl)) rfl
  let ⟨_, hExec⟩ := execProgV2_of_runsV2 hInit hRuns
  let ⟨hWf, hBeh, hNdiv, hPost⟩ := spec_and_behaviorV2_of_exec_eq hExec
  exact ⟨hWf, hNdiv, hBeh, hPost _ rfl⟩

set_option maxRecDepth 4096 in
private theorem concat_callee_returns {p : Program} {dst : Place} {t : BasicBlockId}
    {stack : List FrameState} {cm : CallerMemory} {base : MemoryState} {left right : List UInt8}
    (hBody : Trusted.MirSemantics.getElem? p.bodies 2 = some Captured.body_2)
    (hCM : validCallerMemory cm = true)
    (hBaseScope : memInCallerScope cm base)
    (hL : left.length = 18) (hR : right.length = 18) :
    let expected := bytesVal (left ++ right)
    ∃ fuel, wpUntilV2 p
      (CalleeReturnsV2 p 2 dst t stack cm (fun r memD => r = expected ∧ memD = base))
      (fun _ => False) (fun _ => False) fuel
      (mkStateV2 (calleeFrameV2 2
        (initLocalsLoop Captured.body_2 [bytesVal left, bytesVal right] 0 Captured.body_2.locals) dst t :: stack) cm base) := by
  intro expected
  have hAppLen : (left ++ right).length = 36 := by
    have hAL : ∀ (x y : List UInt8), (x ++ y).length = x.length + y.length := by
      intro x y; induction x with
      | nil => exact (Nat.zero_add _).symm
      | cons _ _ ih => change (_ ++ y).length + 1 = (_ + 1) + y.length; omega
    rw [hAL, hL, hR]
  let ⟨fuel, hWp⟩ := concat_wp_at_ret (p := p) (cm := cm) (base := base) hBody hCM hBaseScope hL hR
  have hLift := wpReachV2_lift_callee (dst := dst) (t := t) (stack := stack) hBody concat_clean_leaf rfl rfl hWp
  refine ⟨fuel, wpUntilV2_mono ?_ (fun _ h => h) (fun _ h => h) hLift⟩
  intro st ⟨frEnd, mEnd, hS, _, _, ls, hFr, hLs0, hDealloc⟩
  cases hFr; rw [hS]
  have hRef : refsValidInMem base (.array tyU8 36) expected = true := by
    have h := refsValidInMem_bytesVal base (left ++ right); rw [hAppLen] at h; exact h
  have hSp : valueAccessSpans base (.array tyU8 36) expected = [] := by
    have h := valueAccessSpans_bytesVal base (left ++ right); rw [hAppLen] at h; exact h
  refine ⟨setRetMeta (some dst) (some t) (frameV2 2 0 219 ls), Captured.body_2,
    _, .array tyU8 36, expected, base,
    rfl, rfl, rfl, rfl, ?_, hBody, rfl, rfl, rfl, rfl, rfl, rfl, hLs0, hDealloc, hRef, ?_, rfl, rfl⟩
  · unfold activeFrameBody; exact hBody
  · change spansPairwiseDisjoint (valueAccessSpans base (.array tyU8 36) expected) = true; rw [hSp]; rfl

/-! ## Body 3: `verify::hashes_eq` -/

private abbrev xorByte (k : Nat) : SymValV2 :=
  .binOp .bitXor (.projIndex 18 k (.arg 0)) (.projIndex 18 k (.arg 1))

private abbrev orXors : Nat → SymValV2
  | 0 => xorByte 0
  | k + 1 => .binOp .bitOr (orXors k) (xorByte (k + 1))

private abbrev hashesEqRetSv : SymValV2 :=
  .binOp .eq (orXors 17) (.conc (byteVal 0))

set_option maxRecDepth 4096 in
private theorem hashesEq_admitted :
    BodyStaticAdmittedV2 Captured.program Captured.body_3 = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem hashesEq_ret_summary :
    symRetSummary (symObsCheckValOnly hashPairArgTys)
      (symExecTreeV2 Captured.body_3 {} 340 (initSymFrameV2 3 Captured.body_3) []) =
      some (.bool, hashesEqRetSv, true, true) := rfl

private def accOrXors (a b : List UInt8) : Nat → UInt8
  | 0 => listGetD a 0 0 ^^^ listGetD b 0 0
  | k + 1 => accOrXors a b k ||| (listGetD a (k + 1) 0 ^^^ listGetD b (k + 1) 0)

private theorem accOrXors_eq_zero_iff (a b : List UInt8) :
    ∀ k, (accOrXors a b k == 0) = true ↔ ∀ j, j ≤ k → listGetD a j 0 = listGetD b j 0
  | 0 => by
    unfold accOrXors
    rw [u8_xor_eq_zero]
    constructor
    · intro h j hj
      have h0 : j = 0 := by omega
      subst h0; exact beq_iff_eq.mp h
    · intro h; exact beq_iff_eq.mpr (h 0 (Nat.le_refl 0))
  | k + 1 => by
    unfold accOrXors
    rw [u8_or_eq_zero, u8_xor_eq_zero]
    constructor
    · intro h j hj
      have hp := (Bool.and_eq_true _ _).mp h
      cases Nat.lt_or_ge j (k + 1) with
      | inl hlt => exact (accOrXors_eq_zero_iff a b k).mp hp.1 j (by omega)
      | inr hge =>
        have hEq : j = k + 1 := by omega
        subst hEq; exact beq_iff_eq.mp hp.2
    · intro h
      have h1 : (accOrXors a b k == 0) = true :=
        (accOrXors_eq_zero_iff a b k).mpr (fun j hj => h j (by omega))
      have h2 : (listGetD a (k + 1) 0 == listGetD b (k + 1) 0) = true :=
        beq_iff_eq.mpr (h (k + 1) (Nat.le_refl _))
      rw [h1, h2]; rfl

private theorem hashesEq_verified (q : Query) (hValid : ValidEntryArgsV2 Captured.body_3 q) :
    ∃ (a b : List UInt8),
      q.args = [bytesVal a, bytesVal b] ∧
      a.length = N ∧ b.length = N ∧
      WellFormedV2 (entryProgForBody Captured.program 3) q ∧
      returnsExact Captured.program 3 q ⟨.bool (bytesEq a b), q.callerMem⟩ := by
  have hArgTys : (Captured.body_3.locals.drop 1).take Captured.body_3.argumentCount = hashPairArgTys := rfl
  have hMatch : checkArgsMatchV2 q.args hashPairArgTys = true := by rw [← hArgTys]; exact hValid.2.1
  rcases q with ⟨args, cm⟩
  cases args with | nil => cases hMatch | cons a0 r1 =>
  have hP0 := (Bool.and_eq_true _ _).mp hMatch
  cases r1 with | nil => cases hP0.2 | cons a1 r2 =>
  have hP1 := (Bool.and_eq_true _ _).mp hP0.2
  cases r2 with | cons _ _ => cases hP1.2 | nil =>
  let ⟨a, hA, hEqA⟩ := checkValV2_byteArray_inv hP0.1
  let ⟨b, hB, hEqB⟩ := checkValV2_byteArray_inv hP1.1
  subst hEqA; subst hEqB
  refine ⟨a, b, rfl, hA, hB, ?_⟩
  let args : List Val := [bytesVal a, bytesVal b]
  let base := entryMemoryWithCaller cm
  let ⟨obs, hTree, hObsChk⟩ := symRetSummary_sound hashesEq_ret_summary
  have hObs : symObligationsHoldV2From args base obs :=
    symObsCheckValOnly_sound hMatch hObsChk
  have hArg0 : (SymValV2.arg 0).evalFrom args base = some (bytesVal a) := by
    rw [SymValV2.evalFrom_arg]; rfl
  have hArg1 : (SymValV2.arg 1).evalFrom args base = some (bytesVal b) := by
    rw [SymValV2.evalFrom_arg]; rfl
  have hXor : ∀ k, k < 18 →
      (xorByte k).evalFrom args base = some (byteVal (listGetD a k 0 ^^^ listGetD b k 0)) := fun k hk =>
    eval_u8_xor (eval_projIndex_bytesVal hArg0 hA hk) (eval_projIndex_bytesVal hArg1 hB hk)
  have hOr : ∀ k, k < 18 → (orXors k).evalFrom args base = some (byteVal (accOrXors a b k)) := by
    intro k
    induction k with
    | zero => intro _; exact hXor 0 (by decide)
    | succ k ih => intro hk; exact eval_u8_or (ih (by omega)) (hXor (k + 1) hk)
  have hRetEv : hashesEqRetSv.evalFrom args base = some (.bool (accOrXors a b 17 == 0)) :=
    eval_u8_eq (hOr 17 (by decide)) (SymValV2.evalFrom_conc args base (byteVal 0))
  have hEqBool : (accOrXors a b 17 == 0) = bytesEq a b := by
    unfold bytesEq
    cases hZ : (accOrXors a b 17 == 0) with
    | true =>
      have hAll := (accOrXors_eq_zero_iff a b 17).mp hZ
      have hEq : a = b := list_eq_of_len_getD 0 a b (by rw [hA, hB]) (fun i hi => hAll i (by rw [hA] at hi; omega))
      subst hEq; exact (beq_self_eq_true a).symm
    | false =>
      cases hAB : (a == b) with
      | false => rfl
      | true =>
        have hEq : a = b := beq_iff_eq.mp hAB
        subst hEq
        have hT := (accOrXors_eq_zero_iff a a 17).mpr (fun _ _ => rfl)
        rw [hT] at hZ; cases hZ
  rw [hEqBool] at hRetEv
  have hRes := symExecV2_entry_wpUntilOkV2
    (p := Captured.program) (defId := 3) (body := Captured.body_3) (q := ⟨args, cm⟩)
    (cuts := {}) (fuel := 340) (stop := fun _ => False)
    (post := fun o => o = .returned ⟨.bool (bytesEq a b), cm⟩)
    (onCutBlock := fun _ _ _ => False) (onCutCall := fun _ _ _ _ _ _ => False)
    rfl hashesEq_admitted hValid rfl
    (fun k hk => by
      dsimp only [Captured.body_3] at hk
      cases k with | zero => exact ⟨_, rfl⟩ | succ k => cases k with | zero => exact ⟨_, rfl⟩ | succ _ => omega)
    hTree
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
    ⟨hObs, base, .bool (bytesEq a b), rfl, hRetEv, rfl, rfl, by rw [extractCallerMemory_entry cm hValid.1]⟩
  let ⟨_, _, hInit, hWp⟩ := hRes
  let ⟨hSat, hNdiv, hBeh⟩ := wellFormed_and_spec_of_wpUntilV2 hInit hWp (fun _ h => False.elim h)
  let ⟨out, hBOut, hEqOut⟩ := hBeh
  subst hEqOut
  exact ⟨hSat.1, hNdiv, hBOut, hSat⟩

/-! ## Body 4: `verify::VerifyingKey::from_bytes` -/

private abbrev pkRefArgTys : List MirTy := [.ref .shared (.array tyU8 36)]

private abbrev pkLoadSv : SymValV2 := .load .entry (.arg 0) (.array tyU8 36)

private abbrev fromBytesRetSv : SymValV2 :=
  .structVal Captured.ty_0
    [.array ((List.range 18).map fun k => .projIndex 36 k pkLoadSv),
     .array ((List.range 18).map fun k => .projIndex 36 (k + 18) pkLoadSv)]

set_option maxRecDepth 4096 in
private theorem fromBytes_admitted :
    BodyStaticAdmittedV2 Captured.program Captured.body_4 = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem fromBytes_ret_summary :
    symRetSummary (symObsCheckEntry pkRefArgTys)
      (symExecTreeV2 Captured.body_4 {} 240 (initSymFrameV2 4 Captured.body_4) []) =
      some (Captured.ty_0, fromBytesRetSv, true, true) := rfl

private theorem fromBytes_verified (q : Query) (hValid : ValidEntryArgsV2 Captured.body_4 q) :
    ∃ (pkPtr : PtrVal) (pk : List UInt8),
      q.args = [.ptr pkPtr] ∧
      readByteArray q.callerMem 36 pkPtr = some pk ∧
      WellFormedV2 (entryProgForBody Captured.program 4) q ∧
      let (pubSeed, root) := specFromBytes pk
      returnsExact Captured.program 4 q ⟨.tuple [bytesVal pubSeed, bytesVal root], q.callerMem⟩ := by
  have hArgTys : (Captured.body_4.locals.drop 1).take Captured.body_4.argumentCount = pkRefArgTys := rfl
  have hMatch : checkArgsMatchV2 q.args pkRefArgTys = true := by rw [← hArgTys]; exact hValid.2.1
  have hRefs0 : refsValidInMemList (entryMemoryWithCaller q.callerMem) pkRefArgTys q.args = true := by
    have hR := hValid.2.2.1; rw [hArgTys] at hR; exact hR
  rcases q with ⟨args, cm⟩
  cases args with | nil => cases hMatch | cons a0 r1 =>
  have hP0 := (Bool.and_eq_true _ _).mp hMatch
  cases r1 with | cons _ _ => cases hP0.2 | nil =>
  let ⟨pkPtr, hEqP, _⟩ := checkValV2_ref_array_inv hP0.1
  subst hEqP
  have hRefPk : refsValidInMem (entryMemoryWithCaller cm) (.ref .shared (.array tyU8 36)) (.ptr pkPtr) = true :=
    ((Bool.and_eq_true _ _).mp hRefs0).1
  let ⟨pk, _, _, hPkLen, _, _, _, _, _, hReadPk, hReadArr⟩ := refValid_byteArray_inv (len := 36) (by decide) hRefPk
  refine ⟨pkPtr, pk, rfl, hReadArr, ?_⟩
  let args : List Val := [.ptr pkPtr]
  let base := entryMemoryWithCaller cm
  let ⟨obs, hTree, hObsChk⟩ := symRetSummary_sound fromBytes_ret_summary
  have hObs : symObligationsHoldV2From args base obs :=
    symObsCheckEntry_sound hMatch hRefs0 hObsChk
  have hLdEv : pkLoadSv.evalFrom args base = some (bytesVal pk) := by
    rw [SymValV2.evalFrom_load]
    change valLoadMem? base (.array tyU8 36) (.ptr pkPtr) = _
    unfold valLoadMem?; dsimp only; rw [hReadPk]
  have hP : ∀ k, k < 36 → (SymValV2.projIndex 36 k pkLoadSv).evalFrom args base =
      some (byteVal (listGetD pk k 0)) := fun k hk => eval_projIndex_bytesVal hLdEv hPkLen hk
  have hCons := evalSymValsV2From_cons args base
  have hNil : evalSymValsV2From args base [] = some [] := rfl
  have hPart1 : (SymValV2.array ((List.range 18).map fun k => .projIndex 36 k pkLoadSv)).evalFrom args base =
      some (bytesVal (pk.take 18)) := by
    rw [SymValV2.evalFrom_array]
    dsimp only [List.range, List.range.loop, List.map]
    have h18 :=
      hCons _ _ _ _ (hP 0 (by decide)) (hCons _ _ _ _ (hP 1 (by decide))
      (hCons _ _ _ _ (hP 2 (by decide)) (hCons _ _ _ _ (hP 3 (by decide))
      (hCons _ _ _ _ (hP 4 (by decide)) (hCons _ _ _ _ (hP 5 (by decide))
      (hCons _ _ _ _ (hP 6 (by decide)) (hCons _ _ _ _ (hP 7 (by decide))
      (hCons _ _ _ _ (hP 8 (by decide)) (hCons _ _ _ _ (hP 9 (by decide))
      (hCons _ _ _ _ (hP 10 (by decide)) (hCons _ _ _ _ (hP 11 (by decide))
      (hCons _ _ _ _ (hP 12 (by decide)) (hCons _ _ _ _ (hP 13 (by decide))
      (hCons _ _ _ _ (hP 14 (by decide)) (hCons _ _ _ _ (hP 15 (by decide))
      (hCons _ _ _ _ (hP 16 (by decide)) (hCons _ _ _ _ (hP 17 (by decide)) hNil)))))))))))))))))
    rw [h18, list_take_18_eq pk hPkLen]; rfl
  have hPart2 : (SymValV2.array ((List.range 18).map fun k => .projIndex 36 (k + 18) pkLoadSv)).evalFrom args base =
      some (bytesVal (pk.drop 18)) := by
    rw [SymValV2.evalFrom_array]
    dsimp only [List.range, List.range.loop, List.map]
    have h18 :=
      hCons _ _ _ _ (hP 18 (by decide)) (hCons _ _ _ _ (hP 19 (by decide))
      (hCons _ _ _ _ (hP 20 (by decide)) (hCons _ _ _ _ (hP 21 (by decide))
      (hCons _ _ _ _ (hP 22 (by decide)) (hCons _ _ _ _ (hP 23 (by decide))
      (hCons _ _ _ _ (hP 24 (by decide)) (hCons _ _ _ _ (hP 25 (by decide))
      (hCons _ _ _ _ (hP 26 (by decide)) (hCons _ _ _ _ (hP 27 (by decide))
      (hCons _ _ _ _ (hP 28 (by decide)) (hCons _ _ _ _ (hP 29 (by decide))
      (hCons _ _ _ _ (hP 30 (by decide)) (hCons _ _ _ _ (hP 31 (by decide))
      (hCons _ _ _ _ (hP 32 (by decide)) (hCons _ _ _ _ (hP 33 (by decide))
      (hCons _ _ _ _ (hP 34 (by decide)) (hCons _ _ _ _ (hP 35 (by decide)) hNil)))))))))))))))))
    rw [h18, list_drop_18_eq pk hPkLen]; rfl
  have hRetEv : fromBytesRetSv.evalFrom args base =
      some (.tuple [bytesVal (pk.take 18), bytesVal (pk.drop 18)]) := by
    rw [SymValV2.evalFrom_structVal, hCons _ _ _ _ hPart1 (hCons _ _ _ _ hPart2 hNil)]
  have hLenTake : (pk.take 18).length = 18 := by rw [list_take_18_eq pk hPkLen]; rfl
  have hLenDrop : (pk.drop 18).length = 18 := by rw [list_drop_18_eq pk hPkLen]; rfl
  have hRefRet : refsValidInMem base Captured.ty_0 (.tuple [bytesVal (pk.take 18), bytesVal (pk.drop 18)]) = true := by
    change refsValidInMem base (.array tyU8 18) (bytesVal (pk.take 18)) &&
           (refsValidInMem base (.array tyU8 18) (bytesVal (pk.drop 18)) && true) = true
    have h1 := refsValidInMem_bytesVal base (pk.take 18); rw [hLenTake] at h1
    have h2 := refsValidInMem_bytesVal base (pk.drop 18); rw [hLenDrop] at h2
    rw [h1, h2]; rfl
  have hSpRet : spansPairwiseDisjoint
      (valueAccessSpans base Captured.ty_0 (.tuple [bytesVal (pk.take 18), bytesVal (pk.drop 18)])) = true := by
    change spansPairwiseDisjoint
      (valueAccessSpans base (.array tyU8 18) (bytesVal (pk.take 18)) ++
       (valueAccessSpans base (.array tyU8 18) (bytesVal (pk.drop 18)) ++ [])) = true
    have h1 := valueAccessSpans_bytesVal base (pk.take 18); rw [hLenTake] at h1
    have h2 := valueAccessSpans_bytesVal base (pk.drop 18); rw [hLenDrop] at h2
    rw [h1, h2]; rfl
  have hRes := symExecV2_entry_wpUntilOkV2
    (p := Captured.program) (defId := 4) (body := Captured.body_4) (q := ⟨args, cm⟩)
    (cuts := {}) (fuel := 240) (stop := fun _ => False)
    (post := fun o => o = .returned ⟨.tuple [bytesVal (pk.take 18), bytesVal (pk.drop 18)], cm⟩)
    (onCutBlock := fun _ _ _ => False) (onCutCall := fun _ _ _ _ _ _ => False)
    rfl fromBytes_admitted hValid rfl
    (fun k hk => by dsimp only [Captured.body_4] at hk; cases k with | zero => exact ⟨_, rfl⟩ | succ _ => omega)
    hTree
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
    ⟨hObs, base, .tuple [bytesVal (pk.take 18), bytesVal (pk.drop 18)], rfl, hRetEv,
      hRefRet, hSpRet, by rw [extractCallerMemory_entry cm hValid.1]⟩
  let ⟨_, _, hInit, hWp⟩ := hRes
  let ⟨hSat, hNdiv, hBeh⟩ := wellFormed_and_spec_of_wpUntilV2 hInit hWp (fun _ h => False.elim h)
  let ⟨out, hBOut, hEqOut⟩ := hBeh
  subst hEqOut
  exact ⟨hSat.1, hNdiv, hBOut, hSat⟩

/-! ## Body 5: `verify::VerifyingKey::to_bytes` -/

set_option maxRecDepth 4096 in
private theorem toBytes_admitted :
    BodyStaticAdmittedV2 Captured.program Captured.body_5 = true := rfl

private theorem toBytes_verified (q : Query) (hValid : ValidEntryArgsV2 Captured.body_5 q) :
    ∃ (vkPtr : PtrVal) (pubSeed root : List UInt8),
      q.args = [.ptr vkPtr] ∧
      (∃ lay,
        loadPtr q.callerMem (.struct_ lay [.array (.int .i8 false) 18, .array (.int .i8 false) 18]) vkPtr =
          some (.tuple [bytesVal pubSeed, bytesVal root])) ∧
      pubSeed.length = N ∧ root.length = N ∧
      WellFormedV2 (entryProgForBody Captured.program 5) q ∧
      returnsExact Captured.program 5 q ⟨bytesVal (specToBytes pubSeed root), q.callerMem⟩ := by
  have hArgTys : (Captured.body_5.locals.drop 1).take Captured.body_5.argumentCount =
      [.ref .shared Captured.ty_0] := rfl
  have hMatch : checkArgsMatchV2 q.args [.ref .shared Captured.ty_0] = true := by
    rw [← hArgTys]; exact hValid.2.1
  have hRefs0 : refsValidInMemList (entryMemoryWithCaller q.callerMem) [.ref .shared Captured.ty_0] q.args = true := by
    have hR := hValid.2.2.1; rw [hArgTys] at hR; exact hR
  rcases q with ⟨args, cm⟩
  cases args with | nil => cases hMatch | cons a0 r1 =>
  have hP0 := (Bool.and_eq_true _ _).mp hMatch
  cases r1 with | cons _ _ => cases hP0.2 | nil =>
  have hPtrInv : ∃ vkPtr, a0 = .ptr vkPtr ∧ vkPtr.width = .isize := by
    cases a0 with
    | ptr pv =>
      unfold checkValV2 at hP0
      have h1 := (Bool.and_eq_true _ _).mp hP0.1
      exact ⟨pv, rfl, IntWidth.beq_iff.mp h1.2⟩
    | boxPtr _ ov => cases ov <;> cases hP0.1
    | optionVal ov => cases ov <;> cases hP0.1
    | _ => cases hP0.1
  let ⟨vkPtr, hEqP, _⟩ := hPtrInv
  subst hEqP
  have hRefVk : refsValidInMem (entryMemoryWithCaller cm) (.ref .shared Captured.ty_0) (.ptr vkPtr) = true :=
    ((Bool.and_eq_true _ _).mp hRefs0).1
  let ⟨pubSeed, root, hLp, hLr, hReadVk, hLoadVk⟩ :=
    refValid_vkStruct_inv (lay := StructLayout.mk 800875806 36 0 [0, 18]) rfl hRefVk
  have hAidEx : ∃ aid, vkPtr.allocId = some aid := by
    unfold loadPtr at hLoadVk
    cases hA : vkPtr.allocId with
    | none => rw [hA] at hLoadVk; cases hLoadVk
    | some aid => exact ⟨aid, rfl⟩
  let ⟨aid, hAid⟩ := hAidEx
  refine ⟨vkPtr, pubSeed, root, rfl, ⟨StructLayout.mk 800875806 36 0 [0, 18], hLoadVk⟩, hLp, hLr, ?_⟩
  let p := entryProgForBody Captured.program 5
  let ctx : BodyCtx := ⟨Captured.program, 5, Captured.body_5⟩
  have hInit := ctx.initStateV2_ok_frameV2 rfl toBytes_admitted hValid rfl
  let base := entryMemoryWithCaller cm
  let vkVal : Val := .tuple [bytesVal pubSeed, bytesVal root]
  let expected := bytesVal (pubSeed ++ root)
  have hChkP : checkValV2 (bytesVal pubSeed) (.array tyU8 18) = true := by
    have h := checkValV2_bytesVal pubSeed; rw [hLp] at h; exact h
  have hChkR : checkValV2 (bytesVal root) (.array tyU8 18) = true := by
    have h := checkValV2_bytesVal root; rw [hLr] at h; exact h
  have hChkVk : checkValV2 vkVal Captured.ty_0 = true := by
    change checkValV2 (bytesVal pubSeed) (.array tyU8 18) &&
           (checkValV2 (bytesVal root) (.array tyU8 18) && true) = true
    rw [hChkP, hChkR]; rfl
  have hAppLen : (pubSeed ++ root).length = 36 := by
    have hAL : ∀ (x y : List UInt8), (x ++ y).length = x.length + y.length := by
      intro x y; induction x with
      | nil => exact (Nat.zero_add _).symm
      | cons _ _ ih => change (_ ++ y).length + 1 = (_ + 1) + y.length; omega
    rw [hAL, hLp, hLr]
  have hChkExp : checkValV2 expected (.array tyU8 36) = true := by
    have h := checkValV2_bytesVal (pubSeed ++ root); rw [hAppLen] at h; exact h
  have hRefExp : refsValidInMem base (.array tyU8 36) expected = true := by
    have h := refsValidInMem_bytesVal base (pubSeed ++ root); rw [hAppLen] at h; exact h
  have hSpExp : valueAccessSpans base (.array tyU8 36) expected = [] := by
    have h := valueAccessSpans_bytesVal base (pubSeed ++ root); rw [hAppLen] at h; exact h
  have hRefsArgs : refsValidInMemList base hashPairArgTys [bytesVal pubSeed, bytesVal root] = true := by
    dsimp only [refsValidInMemList, hashPairArgTys]
    have h1 := refsValidInMem_bytesVal base pubSeed; rw [hLp] at h1
    have h2 := refsValidInMem_bytesVal base root; rw [hLr] at h2
    rw [h1, h2]; rfl
  have hSpArgs : spansPairwiseDisjoint (valueAccessSpansList base hashPairArgTys [bytesVal pubSeed, bytesVal root]) = true := by
    change spansPairwiseDisjoint
      (valueAccessSpans base (.array tyU8 18) (bytesVal pubSeed) ++
       (valueAccessSpans base (.array tyU8 18) (bytesVal root) ++ [])) = true
    have h1 := valueAccessSpans_bytesVal base pubSeed; rw [hLp] at h1
    have h2 := valueAccessSpans_bytesVal base root; rw [hLr] at h2
    rw [h1, h2]; rfl
  let ls01 : List LocalSlot := [.immediate none, .immediate (some (.ptr vkPtr)), .immediate none, .dead, .dead]
  let ls02 : List LocalSlot := [.immediate none, .immediate (some (.ptr vkPtr)), .immediate (some vkVal), .dead, .dead]
  let ls03 : List LocalSlot := [.immediate none, .immediate (some (.ptr vkPtr)), .immediate (some vkVal), .immediate none, .dead]
  let ls04 : List LocalSlot := [.immediate none, .immediate (some (.ptr vkPtr)), .immediate (some vkVal), .immediate (some (bytesVal pubSeed)), .dead]
  let ls05 : List LocalSlot := [.immediate none, .immediate (some (.ptr vkPtr)), .immediate (some vkVal), .immediate (some (bytesVal pubSeed)), .immediate none]
  let ls06 : List LocalSlot := [.immediate none, .immediate (some (.ptr vkPtr)), .immediate (some vkVal), .immediate (some (bytesVal pubSeed)), .immediate (some (bytesVal root))]
  let ls06After : List LocalSlot := [.immediate none, .immediate (some (.ptr vkPtr)), .immediate (some vkVal), .immediate none, .immediate none]
  let ls10 : List LocalSlot := [.immediate (some expected), .immediate (some (.ptr vkPtr)), .immediate (some vkVal), .immediate none, .immediate none]
  let ls13 : List LocalSlot := [.immediate (some expected), .immediate (some (.ptr vkPtr)), .dead, .dead, .dead]
  have h01 : evalStepV2 p (stateV2 (frameV2 5 0 1 ls01) cm base) = .step (stateV2 (frameV2 5 0 2 ls02) cm base) := by
    have hOp : evalOperandToSlotV2 Captured.body_5.locals ls01 base (.copy ⟨1, [.deref]⟩) =
        .ok (Captured.ty_0, some vkVal, ls01, base) := by
      unfold evalOperandToSlotV2 readPlaceV2
      dsimp only [Captured.body_5, ls01, Trusted.MirSemantics.getElem?, isUnsizedTy]
      have hRd := hReadVk
      unfold readMemPtrV2 at hRd
      dsimp only [isUnsizedTy, layoutOfTyV2, layoutOfArrayV2, layoutOfTy] at hRd
      rw [hAid] at hRd ⊢; dsimp only at hRd ⊢
      cases hL : loadIndirectV2 base Captured.ty_0 ⟨aid, vkPtr.offsetBytes.toNat⟩ with
      | error _ => rw [hL] at hRd; cases hRd
      | ok ov => rw [hL] at hRd; cases ov with | none => cases hRd | some v => cases hRd; rfl
    unfold evalStepV2
    dsimp only [p, entryProgForBody, Captured.program, Captured.body_5, activeFrameBody,
      Trusted.MirSemantics.getElem?, attachCallers]
    exact evalStatementV2_assign_ok rfl rfl (evalRvalueV2_use_ok hOp rfl)
      (writePlaceDestV2_local_imm_ok hChkVk rfl rfl)
      (by unfold checkAssignCopyHazardV2 srcPlaceCopySpanV2; dsimp only [Captured.body_5, ls01, Trusted.MirSemantics.getElem?]; rw [hAid]; rfl)
  have h03 : evalStepV2 p (stateV2 (frameV2 5 0 3 ls03) cm base) = .step (stateV2 (frameV2 5 0 4 ls04) cm base) := by
    unfold evalStepV2
    dsimp only [p, entryProgForBody, Captured.program, Captured.body_5, activeFrameBody,
      Trusted.MirSemantics.getElem?, attachCallers]
    exact evalStatementV2_assign_ok rfl rfl (evalRvalueV2_use_ok rfl rfl)
      (writePlaceDestV2_local_imm_ok hChkP rfl rfl) rfl
  have h05 : evalStepV2 p (stateV2 (frameV2 5 0 5 ls05) cm base) = .step (stateV2 (frameV2 5 0 6 ls06) cm base) := by
    unfold evalStepV2
    dsimp only [p, entryProgForBody, Captured.program, Captured.body_5, activeFrameBody,
      Trusted.MirSemantics.getElem?, attachCallers]
    exact evalStatementV2_assign_ok rfl rfl (evalRvalueV2_use_ok rfl rfl)
      (writePlaceDestV2_local_imm_ok hChkR rfl rfl) rfl
  have hCall2 : evalStepV2 p (mkStateV2 [frameV2 5 0 6 ls06] cm base) =
      .step (mkStateV2 [calleeFrameV2 2
        (initLocalsLoop Captured.body_2 [bytesVal pubSeed, bytesVal root] 0 Captured.body_2.locals) ⟨0, []⟩ 1,
        frameV2 5 0 6 ls06After] cm base) :=
    evalStepV2_call_ok (p := p) (caller := frameV2 5 0 6 ls06) (rest := []) (cm := cm)
      (mem := base) (mem1 := base) (body := Captured.body_5) (calleeBody := Captured.body_2)
      (dstTy := .array tyU8 36) (retTy := .array tyU8 36)
      (typedArgs := [(.array tyU8 18, bytesVal pubSeed), (.array tyU8 18, bytesVal root)])
      (locals1 := ls06After) (dslot := .immediate none)
      rfl rfl rfl rfl rfl (fun _ h => by cases h) rfl rfl rfl rfl rfl concat_call_admitted rfl rfl rfl rfl
      (fun h => by cases h) rfl
      (by change (checkValV2 (bytesVal pubSeed) (.array tyU8 18) && (checkValV2 (bytesVal root) (.array tyU8 18) && true)) = true; rw [hChkP, hChkR]; rfl)
      hRefsArgs hSpArgs
  have hSum2 := concat_callee_returns (p := p) (dst := ⟨0, []⟩) (t := 1)
    (stack := [frameV2 5 0 6 ls06After]) (cm := cm) (base := base) (left := pubSeed) (right := root)
    rfl hValid.1 (memInCallerScope_entry cm) hLp hLr
  have hRet : evalStepV2 p (stateV2 (frameV2 5 1 3 ls13) cm base) = .done (.returned ⟨expected, cm⟩) :=
    evalStepV2_return_entry_any hValid.1 rfl rfl rfl rfl rfl rfl rfl rfl hRefExp (by rw [hSpExp]; rfl)
  have hFrom06 : ∃ f, wpUntilOkV2 p (fun _ => False) (fun o => o = .returned ⟨expected, cm⟩) f
      (stateV2 (frameV2 5 0 6 ls06) cm base) := by
    refine wpUntilV2_call (p := p) hCall2 rfl rfl rfl rfl rfl rfl
      (let ⟨f, hf⟩ := hSum2; ⟨f, wpUntilV2_mono (fun _ h => h) (fun _ h => False.elim h) (fun _ h => h) hf⟩) ?_
    intro r memD ⟨hR, hM⟩; rw [hR, hM]
    exact ⟨ls10, base, writePlaceV2_imm_ok hChkExp rfl rfl, 4,
      wpUntilV2_step_eq rfl (wpUntilV2_step_eq rfl (wpUntilV2_step_eq rfl (wpUntilV2_done_eq hRet rfl)))⟩
  let ⟨f06, h06⟩ := hFrom06
  have hInitLs : initLocalsLoop Captured.body_5 [.ptr vkPtr] 0 Captured.body_5.locals =
      [.immediate none, .immediate (some (.ptr vkPtr)), .dead, .dead, .dead] := rfl
  have hRuns : RunsV2 p (fun o => o = .returned ⟨expected, cm⟩)
      (stateV2 (frameV2 5 0 0 (initLocalsLoop Captured.body_5 [.ptr vkPtr] 0 Captured.body_5.locals)) cm base) := by
    rw [hInitLs]
    exact wpUntilV2_to_runsV2
      ⟨f06 + 6, wpUntilV2_step_eq rfl (wpUntilV2_step_eq h01 (wpUntilV2_step_eq rfl
        (wpUntilV2_step_eq h03 (wpUntilV2_step_eq rfl (wpUntilV2_step_eq h05 h06)))))⟩
      (fun _ h => False.elim h)
  let ⟨_, hExec⟩ := execProgV2_of_runsV2 hInit hRuns
  let ⟨hWf, hBeh, hNdiv, hPost⟩ := spec_and_behaviorV2_of_exec_eq hExec
  exact ⟨hWf, hNdiv, hBeh, hPost _ rfl⟩

/-! ## Body 0: `verify::read_hash` -/

private abbrev readHashArgTys : List MirTy := [.ref .shared (.slice tyU8), tyUsize]

private abbrev offIdxSv : Nat → SymValV2
  | 0 => .arg 1
  | k + 1 => .binOp .add (.arg 1) (.conc (usizeVal (k + 1)))

private abbrev readHashElemSv (k : Nat) : SymValV2 :=
  .load .entry (.sliceDynElemPtr .entry tyU8 (.arg 0) (offIdxSv k)) tyU8

private abbrev readHashZeroRet : SymTreeV2 :=
  .ret (.array tyU8 18) (.array (List.replicate 18 (.conc (byteVal 0)))) [] .entry

private abbrev readHashAsserts : Nat → SymTreeV2 → SymTreeV2
  | 0, leaf => leaf
  | n + 1, leaf =>
    readHashAsserts n
      (.assertGuard (.binOp .lt (offIdxSv n) (.sliceLen (.arg 0))) true [] leaf)

private abbrev readHashExpectedTree : SymTreeV2 :=
  .splitBool (.binOp .le (.arg 1) (.sliceLen (.arg 0))) []
    readHashZeroRet
    (.splitBool (.binOp .ge (.binOp .sub (.sliceLen (.arg 0)) (.arg 1)) (.conc (usizeVal 18))) []
      readHashZeroRet
      (readHashAsserts 18
        (.ret (.array tyU8 18) (.array ((List.range 18).map readHashElemSv)) [] .entry)))

private def isOffIdxK : SymValV2 → Option Nat
  | .arg 1 => some 0
  | .binOp .add (.arg 1) (.conc (.scalar ⟨.isize, false, bits⟩)) =>
    if bits.toNat < 18 && 0 < bits.toNat then some bits.toNat else none
  | _ => none

private def isReadHashElem : SymValV2 → Option Nat
  | .load .entry (.sliceDynElemPtr .entry (.int .i8 false) (.arg 0) idx) (.int .i8 false) => isOffIdxK idx
  | _ => none

private def readHashCheckValExtra (path : List Bool) (sv : SymValV2) (ty : MirTy) : Bool :=
  if path == [true, true] then
    match ty, sv with
    | .int .i8 false, _ => (isReadHashElem sv).isSome
    | .array (.int .i8 false) n, .array elems =>
      Nat.beq n 18 && Nat.beq elems.length 18 && elems.all (fun e => (isReadHashElem e).isSome)
    | _, _ => false
  else false

private noncomputable def readHashObsChk (path : List Bool) : SymObligationV2 → Bool
  | .reborrowValid .entry .shared (.slice (.int .i8 false)) (.arg 0) => true
  | .checkVal sv ty =>
    match symInferTy readHashArgTys sv with
    | some ty' => if symTyCompat ty' ty then true else readHashCheckValExtra path sv ty
    | none => readHashCheckValExtra path sv ty
  | .sliceDynElemValid .entry (.int .i8 false) (.arg 0) idx =>
    path == [true, true] && (isOffIdxK idx).isSome
  | .readable .entry (.sliceDynElemPtr .entry (.int .i8 false) (.arg 0) idx) (.int .i8 false) =>
    path == [true, true] && (isOffIdxK idx).isSome
  | _ => false

set_option maxRecDepth 4096 in
private theorem readHash_admitted :
    BodyStaticAdmittedV2 Captured.program Captured.body_0 = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem readHash_summary :
    symTreeSummaryAt readHashObsChk
      (symExecTreeV2 Captured.body_0 {} 300 (initSymFrameV2 0 Captured.body_0) []) =
      some (true, readHashExpectedTree) := rfl

private theorem isOffIdxK_eval {args : List Val} {base : MemoryState}
    {off len : Nat} {idx : SymValV2} {k : Nat}
    (hArg1 : (SymValV2.arg 1).evalFrom args base = some (usizeVal off))
    (hInB : off ≤ len ∧ 18 ≤ len - off) (hLenLt : len < isizeMaxBytes)
    (hIdx : isOffIdxK idx = some k) :
    k < 18 ∧ idx.evalFrom args base = some (usizeVal (off + k)) := by
  have hOffLt : off < Nat.pow 2 64 := by
    have hI : isizeMaxBytes = Nat.pow 2 63 := rfl
    have h63 : Nat.pow 2 63 < Nat.pow 2 64 := by decide
    omega
  cases idx with
  | arg j =>
    cases j with
    | zero => cases hIdx
    | succ j =>
      cases j with
      | zero => cases hIdx; exact ⟨by decide, by rw [Nat.add_zero]; exact hArg1⟩
      | succ _ => cases hIdx
  | binOp op l r =>
    cases op <;> try cases hIdx
    cases l with
    | arg j =>
      cases j with
      | zero => cases hIdx
      | succ j =>
        cases j with
        | succ _ => cases hIdx
        | zero =>
          cases r with
          | conc v =>
            cases v with
            | scalar sv =>
              rcases sv with ⟨w, s, bits⟩
              cases w <;> try cases hIdx
              cases s <;> try cases hIdx
              change (if bits.toNat < 18 && 0 < bits.toNat then some bits.toNat else none) = some k at hIdx
              cases hC : (decide (bits.toNat < 18) && decide (0 < bits.toNat)) with
              | false => rw [ite_bool_false hC] at hIdx; cases hIdx
              | true =>
                rw [ite_bool_true hC] at hIdx; cases hIdx
                have hP := (Bool.and_eq_true _ _).mp hC
                have hKLt : bits.toNat < 18 := of_decide_eq_true hP.1
                have hBv : bits = BitVec.ofNat 128 bits.toNat := by
                  apply bitVec_eq_of_toNat_eq
                  rw [bv_toNat_ofNat_of_lt (Nat.lt_trans hKLt (by decide))]
                have hSumLt : off + bits.toNat < Nat.pow 2 64 := by
                  have hI : isizeMaxBytes = Nat.pow 2 63 := rfl
                  have h63 : Nat.pow 2 63 < Nat.pow 2 64 := by decide
                  omega
                refine ⟨hKLt, ?_⟩
                have hEv := eval_usize_add hArg1 (SymValV2.evalFrom_conc args base (usizeVal bits.toNat)) hSumLt
                dsimp only [usizeVal] at hEv; rw [← hBv] at hEv; exact hEv
            | _ => cases hIdx
          | _ => cases hIdx
    | _ => cases hIdx
  | _ => cases hIdx

private theorem readHash_verified (q : Query) (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    ∃ (ptr : PtrVal) (len : UInt64) (off : ScalarVal) (bs : List UInt8),
      q.args = [.slicePtr ptr len, .scalar off] ∧
      readByteSlice q.callerMem ptr len.toNat = some bs ∧
      WellFormedV2 (entryProgForBody Captured.program 0) q ∧
      returnsExact Captured.program 0 q ⟨bytesVal (specReadHash bs off.bits.toNat), q.callerMem⟩ := by
  have hArgTys : (Captured.body_0.locals.drop 1).take Captured.body_0.argumentCount = readHashArgTys := rfl
  have hMatch : checkArgsMatchV2 q.args readHashArgTys = true := by rw [← hArgTys]; exact hValid.2.1
  have hRefs0 : refsValidInMemList (entryMemoryWithCaller q.callerMem) readHashArgTys q.args = true := by
    have hR := hValid.2.2.1; rw [hArgTys] at hR; exact hR
  rcases q with ⟨args, cm⟩
  cases args with | nil => cases hMatch | cons a0 r1 =>
  have hP0 := (Bool.and_eq_true _ _).mp hMatch
  cases r1 with | nil => cases hP0.2 | cons a1 r2 =>
  have hP1 := (Bool.and_eq_true _ _).mp hP0.2
  cases r2 with | cons _ _ => cases hP1.2 | nil =>
  let ⟨ptr, len, hEqS, _⟩ := checkValV2_slice_u8_inv hP0.1
  let ⟨offBits, hEqOff, hOffLt64, _⟩ := checkValV2_uint_inv hP1.1
  subst hEqS; subst hEqOff
  have hRefS : refsValidInMem (entryMemoryWithCaller cm) (.ref .shared (.slice tyU8)) (.slicePtr ptr len) = true :=
    ((Bool.and_eq_true _ _).mp hRefs0).1
  let ⟨bs, hSliceInv⟩ := byteSliceInv_of_refValid hValid.1 hRefS
  have hReadSlice : readByteSlice cm ptr len.toNat = some bs := readByteSlice_of_inv hSliceInv
  let off : Nat := offBits.toNat
  have hOffBv : offBits = BitVec.ofNat 128 off := by
    apply bitVec_eq_of_toNat_eq
    rw [bv_toNat_ofNat_of_lt (Nat.lt_trans hOffLt64 (by decide))]
  refine ⟨ptr, len, ⟨.isize, false, offBits⟩, bs, rfl, hReadSlice, ?_⟩
  let qArgs : List Val := [.slicePtr ptr len, .scalar ⟨.isize, false, offBits⟩]
  let base := entryMemoryWithCaller cm
  have hArg0 : (SymValV2.arg 0).evalFrom qArgs base = some (.slicePtr ptr len) := by
    rw [SymValV2.evalFrom_arg]; rfl
  have hArg1 : (SymValV2.arg 1).evalFrom qArgs base = some (usizeVal off) := by
    rw [SymValV2.evalFrom_arg]
    change some (Val.scalar ⟨.isize, false, offBits⟩) = some (Val.scalar ⟨.isize, false, BitVec.ofNat 128 off⟩)
    rw [hOffBv]
  have hLenEv : (SymValV2.sliceLen (.arg 0)).evalFrom qArgs base = some (usizeVal len.toNat) :=
    eval_sliceLen hArg0
  have hLenLt64 : len.toNat < Nat.pow 2 64 := Proof.Common.u64_toNat_lt len
  have hOffLt64' : off < Nat.pow 2 64 := hOffLt64
  have hBsLen : bs.length = len.toNat := hSliceInv.1
  have hLenIsize : len.toNat < isizeMaxBytes := hSliceInv.2.1
  let H : List Bool → Prop := fun path => path = [true, true] → off ≤ len.toNat ∧ 18 ≤ len.toNat - off
  have hElemEv' : ∀ (idx : SymValV2) (k : Nat), off ≤ len.toNat ∧ 18 ≤ len.toNat - off →
      isOffIdxK idx = some k →
      k < 18 ∧
      (SymValV2.load .entry (.sliceDynElemPtr .entry tyU8 (.arg 0) idx) tyU8).evalFrom qArgs base =
        some (byteVal (listGetD bs (off + k) 0)) := by
    intro idx k hInB hIdx
    let ⟨hKLt, hIdxEv⟩ := isOffIdxK_eval hArg1 hInB hLenIsize hIdx
    let ⟨aid, _, _, _, _, hDyn, _, hLd⟩ := byteSliceInv_elemPtr_load hSliceInv (by omega : off + k < len.toNat)
    refine ⟨hKLt, ?_⟩
    rw [SymValV2.evalFrom_load]
    have hMemE : SymMemV2.entry.evalFrom qArgs base = some base := rfl
    have hPtrEv : (SymValV2.sliceDynElemPtr .entry tyU8 (.arg 0) idx).evalFrom qArgs base =
        some (.ptr ⟨some aid, UInt64.ofNat (ptr.offsetBytes.toNat + (off + k)), .isize⟩) := by
      rw [SymValV2.evalFrom_sliceDynElemPtr, hMemE, hArg0, hIdxEv]; exact hDyn
    rw [hMemE, hPtrEv]; exact hLd
  have hObs : ∀ path o, H path → readHashObsChk path o = true → symObligationHoldsV2From qArgs base o := by
    intro path o hH hChk
    have hI63 : isizeMaxBytes = Nat.pow 2 63 := rfl
    have h63 : Nat.pow 2 63 < Nat.pow 2 64 := by decide
    cases o with
    | reborrowValid m rm pt sv =>
      cases m <;> try cases hChk
      cases rm <;> try cases hChk
      cases pt with
      | slice et =>
        cases et with
        | int w s =>
          cases w <;> try cases hChk
          cases s <;> try cases hChk
          cases sv with
          | arg j =>
            cases j with
            | succ _ => cases hChk
            | zero =>
              exact ⟨base, .slicePtr ptr len, rfl, hArg0, refValidInMem_shared_of_byteSliceInv hSliceInv⟩
          | _ => cases hChk
        | _ => cases hChk
      | _ => cases hChk
    | checkVal sv ty =>
      have hExtra : readHashCheckValExtra path sv ty = true →
          symObligationHoldsV2From qArgs base (.checkVal sv ty) := by
        intro hEx
        unfold readHashCheckValExtra at hEx
        cases hPath : (path == [true, true]) with
        | false => rw [ite_bool_false hPath] at hEx; cases hEx
        | true =>
          rw [ite_bool_true hPath] at hEx
          have hInB := hH (beq_iff_eq.mp hPath)
          cases ty with
          | int w s =>
            cases w <;> try (change false = true at hEx; cases hEx)
            cases s <;> try (change false = true at hEx; cases hEx)
            cases hEl : isReadHashElem sv with
            | none => change (isReadHashElem sv).isSome = true at hEx; rw [hEl] at hEx; cases hEx
            | some k =>
              cases sv with
              | load m ptr' pt' =>
                cases m <;> try (change none = some k at hEl; cases hEl)
                cases ptr' with
                | sliceDynElemPtr m2 et2 sl2 idx2 =>
                  cases m2 <;> try (change none = some k at hEl; cases hEl)
                  cases et2 with
                  | int w2 s2 =>
                    cases w2 <;> try (change none = some k at hEl; cases hEl)
                    cases s2 <;> try (change none = some k at hEl; cases hEl)
                    cases sl2 with
                    | arg j =>
                      cases j with
                      | succ _ => change none = some k at hEl; cases hEl
                      | zero =>
                        cases pt' with
                        | int w' s' =>
                          cases w' <;> try (change none = some k at hEl; cases hEl)
                          cases s' <;> try (change none = some k at hEl; cases hEl)
                          let ⟨_, hEv⟩ := hElemEv' idx2 k hInB hEl
                          exact ⟨byteVal (listGetD bs (off + k) 0), hEv, checkValV2_byteVal _⟩
                        | _ => change none = some k at hEl; cases hEl
                    | _ => change none = some k at hEl; cases hEl
                  | _ => change none = some k at hEl; cases hEl
                | _ => change none = some k at hEl; cases hEl
              | _ => change none = some k at hEl; cases hEl
          | array et n =>
            cases et with
            | int w s =>
              cases w <;> try (change false = true at hEx; cases hEx)
              cases s <;> try (change false = true at hEx; cases hEx)
              cases sv with
              | array elems =>
                have hP := (Bool.and_eq_true _ _).mp hEx
                have hP1 := (Bool.and_eq_true _ _).mp hP.1
                have hN18 : n = 18 := Nat.eq_of_beq_eq_true hP1.1
                have hELen : elems.length = n := by rw [hN18]; exact Nat.eq_of_beq_eq_true hP1.2
                have hEvList : ∀ xs : List SymValV2, xs.all (fun e => (isReadHashElem e).isSome) = true →
                    ∃ vs : List Val, evalSymValsV2From qArgs base xs = some vs ∧
                      vs.length = xs.length ∧ checkValUniformV2 (fun x => checkValV2 x tyU8) vs = true := by
                  intro xs
                  induction xs with
                  | nil => intro _; exact ⟨[], rfl, rfl, rfl⟩
                  | cons x xr ih =>
                    intro hx
                    unfold List.all at hx
                    have hp := (Bool.and_eq_true _ _).mp hx
                    let ⟨vs, hVs, hVL, hVU⟩ := ih hp.2
                    cases hEl : isReadHashElem x with
                    | none => have hX : (isReadHashElem x).isSome = true := hp.1; rw [hEl] at hX; cases hX
                    | some k =>
                      cases x with
                      | load m ptr' pt' =>
                        cases m <;> try (change none = some k at hEl; cases hEl)
                        cases ptr' with
                        | sliceDynElemPtr m2 et2 sl2 idx2 =>
                          cases m2 <;> try (change none = some k at hEl; cases hEl)
                          cases et2 with
                          | int w2 s2 =>
                            cases w2 <;> try (change none = some k at hEl; cases hEl)
                            cases s2 <;> try (change none = some k at hEl; cases hEl)
                            cases sl2 with
                            | arg j =>
                              cases j with
                              | succ _ => change none = some k at hEl; cases hEl
                              | zero =>
                                cases pt' with
                                | int w' s' =>
                                  cases w' <;> try (change none = some k at hEl; cases hEl)
                                  cases s' <;> try (change none = some k at hEl; cases hEl)
                                  let ⟨_, hEv⟩ := hElemEv' idx2 k hInB hEl
                                  exact ⟨byteVal (listGetD bs (off + k) 0) :: vs,
                                    evalSymValsV2From_cons qArgs base _ _ _ _ hEv hVs,
                                    congrArg Nat.succ hVL,
                                    by dsimp only [checkValUniformV2]; rw [checkValV2_byteVal, hVU]; rfl⟩
                                | _ => change none = some k at hEl; cases hEl
                            | _ => change none = some k at hEl; cases hEl
                          | _ => change none = some k at hEl; cases hEl
                        | _ => change none = some k at hEl; cases hEl
                      | _ => change none = some k at hEl; cases hEl
                let ⟨vs, hVs, hVL, hVU⟩ := hEvList elems hP.2
                refine ⟨.array vs, by rw [SymValV2.evalFrom_array, hVs], ?_⟩
                rw [checkValV2_array_eq, hVL, hELen, Nat.beq_refl, hVU]; rfl
              | _ => change false = true at hEx; cases hEx
            | _ => change false = true at hEx; cases hEx
          | _ => change false = true at hEx; cases hEx
      dsimp only [readHashObsChk] at hChk
      cases hInf : symInferTy readHashArgTys sv with
      | some ty' =>
        rw [hInf] at hChk
        change (if symTyCompat ty' ty then true else readHashCheckValExtra path sv ty) = true at hChk
        cases hComp : symTyCompat ty' ty with
        | true =>
          let ⟨v, hEv, hC⟩ := symInferTy_sound (base := base) hMatch hInf
          exact ⟨v, hEv, checkValV2_of_symTyCompat hC hComp⟩
        | false =>
          rw [ite_bool_false hComp] at hChk
          exact hExtra hChk
      | none =>
        rw [hInf] at hChk
        exact hExtra hChk
    | sliceDynElemValid m et sl idx =>
      cases m <;> try cases hChk
      cases et with
      | int w s =>
        cases w <;> try cases hChk
        cases s <;> try cases hChk
        cases sl with
        | arg j =>
          cases j with
          | succ _ => cases hChk
          | zero =>
            have hP := (Bool.and_eq_true _ _).mp hChk
            have hInB := hH (beq_iff_eq.mp hP.1)
            cases hIdx : isOffIdxK idx with
            | none => rw [hIdx] at hP; cases hP.2
            | some k =>
              let ⟨hKLt, hIdxEv⟩ := isOffIdxK_eval hArg1 hInB hLenIsize hIdx
              let ⟨aid, _, _, hAddr, hOffBlt, _, _, _⟩ := byteSliceInv_elemPtr_load hSliceInv (by omega : off + k < len.toNat)
              have hNatEq : (BitVec.ofNat 128 (off + k)).toNat = off + k :=
                bv_toNat_ofNat_of_lt (Nat.lt_trans (by omega : off + k < Nat.pow 2 64) (by decide))
              refine ⟨base, ptr, len, ⟨.isize, false, BitVec.ofNat 128 (off + k)⟩, aid, ptr.offsetBytes.toNat + (off + k),
                rfl, hArg0, hIdxEv, rfl, rfl, ?_, hOffBlt⟩
              rw [hNatEq]; exact hAddr
        | _ => cases hChk
      | _ => cases hChk
    | readable m ptr' pt =>
      cases m <;> try (change false = true at hChk; cases hChk)
      cases ptr' with
      | sliceDynElemPtr m2 et2 sl2 idx2 =>
        cases m2 <;> try (change false = true at hChk; cases hChk)
        cases et2 with
        | int w2 s2 =>
          cases w2 <;> try (change false = true at hChk; cases hChk)
          cases s2 <;> try (change false = true at hChk; cases hChk)
          cases sl2 with
          | arg j =>
            cases j with
            | succ _ => change false = true at hChk; cases hChk
            | zero =>
              cases pt with
              | int w s =>
                cases w <;> try (change false = true at hChk; cases hChk)
                cases s <;> try (change false = true at hChk; cases hChk)
                have hP := (Bool.and_eq_true _ _).mp hChk
                have hInB := hH (beq_iff_eq.mp hP.1)
                cases hIdx : isOffIdxK idx2 with
                | none => rw [hIdx] at hP; cases hP.2
                | some k =>
                  let ⟨hKLt, hIdxEv⟩ := isOffIdxK_eval hArg1 hInB hLenIsize hIdx
                  let ⟨aid, _, _, _, _, hDyn, hRead, _⟩ := byteSliceInv_elemPtr_load hSliceInv (by omega : off + k < len.toNat)
                  have hPtrEv : (SymValV2.sliceDynElemPtr .entry tyU8 (.arg 0) idx2).evalFrom qArgs base =
                      some (.ptr ⟨some aid, UInt64.ofNat (ptr.offsetBytes.toNat + (off + k)), .isize⟩) := by
                    rw [SymValV2.evalFrom_sliceDynElemPtr]
                    change (match some base with
                      | none => none
                      | some ms =>
                        match (SymValV2.arg 0).evalFrom qArgs base with
                        | none => none
                        | some sv =>
                          match idx2.evalFrom qArgs base with
                          | none => none
                          | some iv => valSliceDynElemPtr? ms tyU8 sv iv) = _
                    rw [hArg0, hIdxEv]; exact hDyn
                  exact ⟨base, _, byteVal (listGetD bs (off + k) 0), rfl, hPtrEv, hRead⟩
              | _ => change false = true at hChk; cases hChk
          | _ => change false = true at hChk; cases hChk
        | _ => change false = true at hChk; cases hChk
      | _ => change false = true at hChk; cases hChk
    | _ => change false = true at hChk; cases hChk
  let post : TerminalOut → Prop := fun o => o = .returned ⟨bytesVal (specReadHash bs off), cm⟩
  have hZeroRet : ∀ path, H path → ¬ (off ≤ len.toNat ∧ 18 ≤ len.toNat - off) →
      SymTreeHoldsPath (entryProgForBody Captured.program 0) ⟨qArgs, cm⟩ base post
        (fun _ _ _ => False) (fun _ _ _ _ _ _ => False) H readHashZeroRet path := by
    intro path hHp hNotIn
    have hSpecZ : specReadHash bs off = List.replicate 18 0 := by
      unfold specReadHash
      have hCond : (decide (off ≤ bs.length) && decide (N ≤ bs.length - off)) = false := by
        rw [hBsLen]
        cases h1 : decide (off ≤ len.toNat) with
        | false => rfl
        | true =>
          have h1' := of_decide_eq_true h1
          have h2 : decide (18 ≤ len.toNat - off) = false := decide_eq_false (fun h2 => hNotIn ⟨h1', h2⟩)
          exact h2
      rw [hCond]; rfl
    refine ⟨hHp, base, bytesVal (List.replicate 18 0), rfl, rfl,
      refsValidInMem_bytesVal base (List.replicate 18 0), ?_, ?_⟩
    · have hSp := valueAccessSpans_bytesVal base (List.replicate 18 0)
      change valueAccessSpans base (.array tyU8 18) (bytesVal (List.replicate 18 0)) = [] at hSp
      rw [hSp]; rfl
    · dsimp only [post]; rw [extractCallerMemory_entry cm hValid.1, hSpecZ]
  have hStripped : SymTreeHoldsPath (entryProgForBody Captured.program 0) ⟨qArgs, cm⟩ base post
      (fun _ _ _ => False) (fun _ _ _ _ _ _ => False) H readHashExpectedTree [] := by
    refine ⟨(fun h => by cases h), decide (off ≤ len.toNat),
      eval_usize_le hArg1 hLenEv hOffLt64' hLenLt64, ?_, ?_⟩
    · intro hF
      exact hZeroRet [false] (fun h => by cases h) (fun h => by have := of_decide_eq_false hF; exact this h.1)
    · intro hT
      have hLe : off ≤ len.toNat := of_decide_eq_true hT
      have hSubEv : (SymValV2.binOp .sub (.sliceLen (.arg 0)) (.arg 1)).evalFrom qArgs base =
          some (usizeVal (len.toNat - off)) := eval_usize_sub hLenEv hArg1 hLenLt64 hLe
      have hGeEv : (SymValV2.binOp .ge (.binOp .sub (.sliceLen (.arg 0)) (.arg 1)) (.conc (usizeVal 18))).evalFrom qArgs base =
          some (.bool (decide (18 ≤ len.toNat - off))) :=
        eval_usize_ge hSubEv (SymValV2.evalFrom_conc qArgs base (usizeVal 18)) (by omega) (by decide)
      refine ⟨(fun h => by cases h), decide (18 ≤ len.toNat - off), hGeEv, ?_, ?_⟩
      · intro hF2
        exact hZeroRet [true, false] (fun h => by cases h)
          (fun h => by have := of_decide_eq_false hF2; exact this h.2)
      · intro hT2
        have hGe : 18 ≤ len.toNat - off := of_decide_eq_true hT2
        have hInB : off ≤ len.toNat ∧ 18 ≤ len.toNat - off := ⟨hLe, hGe⟩
        have hHtt : H [true, true] := fun _ => hInB
        have hI : isizeMaxBytes = Nat.pow 2 63 := rfl
        have h63 : Nat.pow 2 63 < Nat.pow 2 64 := by decide
        have hAssertStep : ∀ (n : Nat) (leaf : SymTreeV2), n ≤ 18 →
            SymTreeHoldsPath (entryProgForBody Captured.program 0) ⟨qArgs, cm⟩ base post
              (fun _ _ _ => False) (fun _ _ _ _ _ _ => False) H leaf [true, true] →
            SymTreeHoldsPath (entryProgForBody Captured.program 0) ⟨qArgs, cm⟩ base post
              (fun _ _ _ => False) (fun _ _ _ _ _ _ => False) H (readHashAsserts n leaf) [true, true] := by
          intro n
          induction n with
          | zero => intro leaf _ hL; exact hL
          | succ m ih =>
            intro leaf hm hL
            apply ih _ (by omega)
            have hIdxM : (offIdxSv m).evalFrom qArgs base = some (usizeVal (off + m)) := by
              cases m with
              | zero => rw [Nat.add_zero]; exact hArg1
              | succ r =>
                exact eval_usize_add hArg1 (SymValV2.evalFrom_conc qArgs base (usizeVal (r + 1))) (by omega)
            have hLtM : (SymValV2.binOp .lt (offIdxSv m) (.sliceLen (.arg 0))).evalFrom qArgs base =
                some (.bool true) := by
              rw [eval_usize_lt hIdxM hLenEv (by omega) hLenLt64,
                  decide_eq_true (by omega)]
            exact ⟨hHtt, hLtM, hL⟩
        change SymTreeHoldsPath (entryProgForBody Captured.program 0) ⟨qArgs, cm⟩ base post
          (fun _ _ _ => False) (fun _ _ _ _ _ _ => False) H
          (readHashAsserts 18 (.ret (.array tyU8 18) (.array ((List.range 18).map readHashElemSv)) [] .entry))
          [true, true]
        apply hAssertStep 18 _ (Nat.le_refl 18)
        have hEvK : ∀ k, k < 18 → (readHashElemSv k).evalFrom qArgs base =
            some (byteVal (listGetD bs (off + k) 0)) := by
          intro k hk
          have hIsK : isOffIdxK (offIdxSv k) = some k := by
            cases k with
            | zero => rfl
            | succ r =>
              change (if (BitVec.ofNat 128 (r + 1)).toNat < 18 && 0 < (BitVec.ofNat 128 (r + 1)).toNat
                then some (BitVec.ofNat 128 (r + 1)).toNat else none) = some (r + 1)
              have hBvN : (BitVec.ofNat 128 (r + 1)).toNat = r + 1 :=
                bv_toNat_ofNat_of_lt (Nat.lt_trans hk (by decide))
              rw [hBvN, decide_eq_true hk, decide_eq_true (Nat.succ_pos r)]; rfl
          exact (hElemEv' (offIdxSv k) k hInB hIsK).2
        have hCons := evalSymValsV2From_cons qArgs base
        have hNil : evalSymValsV2From qArgs base [] = some [] := rfl
        have hArrEv : (SymValV2.array ((List.range 18).map readHashElemSv)).evalFrom qArgs base =
            some (bytesVal ((bs.drop off).take 18)) := by
          rw [SymValV2.evalFrom_array]
          dsimp only [List.range, List.range.loop, List.map]
          have h18 :=
            hCons _ _ _ _ (hEvK 0 (by decide)) (hCons _ _ _ _ (hEvK 1 (by decide))
            (hCons _ _ _ _ (hEvK 2 (by decide)) (hCons _ _ _ _ (hEvK 3 (by decide))
            (hCons _ _ _ _ (hEvK 4 (by decide)) (hCons _ _ _ _ (hEvK 5 (by decide))
            (hCons _ _ _ _ (hEvK 6 (by decide)) (hCons _ _ _ _ (hEvK 7 (by decide))
            (hCons _ _ _ _ (hEvK 8 (by decide)) (hCons _ _ _ _ (hEvK 9 (by decide))
            (hCons _ _ _ _ (hEvK 10 (by decide)) (hCons _ _ _ _ (hEvK 11 (by decide))
            (hCons _ _ _ _ (hEvK 12 (by decide)) (hCons _ _ _ _ (hEvK 13 (by decide))
            (hCons _ _ _ _ (hEvK 14 (by decide)) (hCons _ _ _ _ (hEvK 15 (by decide))
            (hCons _ _ _ _ (hEvK 16 (by decide)) (hCons _ _ _ _ (hEvK 17 (by decide)) hNil)))))))))))))))))
          rw [h18, list_drop_take_18_eq bs off (by omega), Nat.add_zero]; rfl
        have hSpecIn : specReadHash bs off = (bs.drop off).take 18 := by
          unfold specReadHash
          have hGeN : N ≤ len.toNat - off := hGe
          rw [hBsLen, decide_eq_true hLe, decide_eq_true hGeN, ite_bool_true (b := true && true) rfl]
          dsimp only [N, List.range, List.range.loop, List.map]
          rw [list_drop_take_18_eq bs off (by omega), Nat.add_zero]
        have hOutLen : ((bs.drop off).take 18).length = 18 := list_drop_take_len off 18 bs (by omega)
        refine ⟨hHtt, base, bytesVal ((bs.drop off).take 18), rfl, hArrEv, ?_, ?_, ?_⟩
        · have h := refsValidInMem_bytesVal base ((bs.drop off).take 18); rw [hOutLen] at h; exact h
        · have h := valueAccessSpans_bytesVal base ((bs.drop off).take 18); rw [hOutLen] at h
          change spansPairwiseDisjoint (valueAccessSpans base (.array tyU8 18) _) = true; rw [h]; rfl
        · dsimp only [post]; rw [extractCallerMemory_entry cm hValid.1, hSpecIn]
  let ⟨t, hExec, hHolds⟩ := symTreeSummaryAt_sound readHash_summary hObs hStripped
  let ⟨_, _, hInit, hWp⟩ := symExecV2_entry_wpUntilOkV2
    (p := Captured.program) (defId := 0) (body := Captured.body_0) (q := ⟨qArgs, cm⟩)
    (cuts := {}) (fuel := 300) (stop := fun _ => False) (post := post)
    (onCutBlock := fun _ _ _ => False) (onCutCall := fun _ _ _ _ _ _ => False)
    rfl readHash_admitted hValid rfl
    (fun k hk => by dsimp only [Captured.body_0] at hk; cases k with | zero => exact ⟨_, rfl⟩ | succ k => cases k with | zero => exact ⟨_, rfl⟩ | succ _ => omega)
    hExec (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h) hHolds
  let ⟨hSat, hNdiv, hBeh⟩ := wellFormed_and_spec_of_wpUntilV2 hInit hWp (fun _ h => False.elim h)
  let ⟨out, hBOut, hEqOut⟩ := hBeh
  subst hEqOut
  exact ⟨hSat.1, hNdiv, hBOut, hSat⟩

/-! ## Body 1: `verify::write_hash` -/

private abbrev writeHashArgTys : List MirTy :=
  [.ref .mut (.slice tyU8), tyUsize, .ref .shared (.array tyU8 18)]

private abbrev hLoadSv : SymValV2 := .load .entry (.arg 2) (.array tyU8 18)

private abbrev writeHashMem : Nat → SymMemV2
  | 0 => .entry
  | k + 1 =>
    .store (writeHashMem k)
      (.sliceDynElemPtr (writeHashMem k) tyU8 (.arg 0) (offIdxSv k))
      tyU8 (.projIndex 18 k hLoadSv)

private abbrev writeHashAsserts : Nat → SymTreeV2 → SymTreeV2
  | 0, leaf => leaf
  | n + 1, leaf =>
    writeHashAsserts n
      (.assertGuard (.binOp .lt (offIdxSv n) (.sliceLen (.arg 0))) true [] leaf)

private abbrev writeHashExpectedTree : SymTreeV2 :=
  .splitBool (.binOp .le (.arg 1) (.sliceLen (.arg 0))) []
    (.ret .unit (.conc .unit) [] .entry)
    (.splitBool (.binOp .ge (.binOp .sub (.sliceLen (.arg 0)) (.arg 1)) (.conc (usizeVal 18))) []
      (.ret .unit (.conc .unit) [] .entry)
      (writeHashAsserts 18
        (.ret .unit (.conc .unit) [] (writeHashMem 18))))

private def isHLoad : SymValV2 → Bool
  | .load .entry (.arg 2) (.array (.int .i8 false) n) => Nat.beq n 18
  | _ => false

private def isHProj : SymValV2 → Option Nat
  | .projIndex n k ld => if Nat.beq n 18 && decide (k < 18) && isHLoad ld then some k else none
  | _ => none

private def isWriteHashMemK : Nat → SymMemV2 → Option Nat
  | 0, m =>
    match m with
    | .entry => some 0
    | .store _ _ _ _ => none
  | fuel + 1, m =>
    match m with
    | .entry => some 0
    | .store m0 (.sliceDynElemPtr m' (.int .i8 false) (.arg 0) idx) (.int .i8 false) val =>
      match isWriteHashMemK fuel m0, isWriteHashMemK fuel m', isOffIdxK idx, isHProj val with
      | some j, some j', some k, some k' =>
        if j == k && j' == k && k' == k then some (k + 1) else none
      | _, _, _, _ => none
    | .store _ _ _ _ => none

private def writeHashCheckValExtra (path : List Bool) (sv : SymValV2) (ty : MirTy) : Bool :=
  if path == [true, true] then
    match ty with
    | .array (.int .i8 false) n => Nat.beq n 18 && isHLoad sv
    | .int .i8 false => (isHProj sv).isSome
    | _ => false
  else false

private noncomputable def writeHashObsChk (path : List Bool) : SymObligationV2 → Bool
  | .reborrowValid m rm pt sv =>
    match rm with
    | .shared =>
      match m, pt, sv with
      | .entry, .slice (.int .i8 false), .arg 0 => true
      | _, _, _ => false
    | .mut =>
      match pt, sv with
      | .slice (.int .i8 false), .arg 0 => path == [true, true] && (isWriteHashMemK 20 m).isSome
      | _, _ => false
  | .readable .entry (.arg 2) (.array (.int .i8 false) n) =>
    path == [true, true] && Nat.beq n 18
  | .sliceDynElemValid m (.int .i8 false) (.arg 0) idx =>
    if path == [true, true] then
      match isWriteHashMemK 20 m, isOffIdxK idx with
      | some j, some k => j == k && decide (k < 18)
      | _, _ => false
    else false
  | .writable m (.sliceDynElemPtr m' (.int .i8 false) (.arg 0) idx) (.int .i8 false) val =>
    if path == [true, true] then
      match isWriteHashMemK 20 m, isWriteHashMemK 20 m', isOffIdxK idx, isHProj val with
      | some j, some j', some k, some k' => j == k && j' == k && k' == k
      | _, _, _, _ => false
    else false
  | .checkVal sv ty =>
    match symInferTy writeHashArgTys sv with
    | some ty' => if symTyCompat ty' ty then true else writeHashCheckValExtra path sv ty
    | none => writeHashCheckValExtra path sv ty
  | _ => false

set_option maxRecDepth 4096 in
private theorem writeHash_admitted :
    BodyStaticAdmittedV2 Captured.program Captured.body_1 = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem writeHash_summary :
    symTreeSummaryAt writeHashObsChk
      (symExecTreeV2 Captured.body_1 {} 400 (initSymFrameV2 1 Captured.body_1) []) =
      some (true, writeHashExpectedTree) := rfl

private theorem isHLoad_eq {sv : SymValV2} (h : isHLoad sv = true) : sv = hLoadSv := by
  cases sv with
  | load m ptr pt =>
    cases m <;> try cases h
    cases ptr with
    | arg j =>
      cases j with
      | zero => cases h
      | succ j =>
        cases j with
        | zero => cases h
        | succ j =>
          cases j with
          | succ _ => cases h
          | zero =>
            cases pt with
            | array et n =>
              cases et with
              | int w s =>
                cases w <;> try cases h
                cases s <;> try cases h
                have h18 : n = 18 := Nat.eq_of_beq_eq_true h
                subst h18; rfl
              | _ => cases h
            | _ => cases h
    | _ => cases h
  | _ => cases h

private theorem isHProj_eq {sv : SymValV2} {k : Nat} (h : isHProj sv = some k) :
    k < 18 ∧ sv = .projIndex 18 k hLoadSv := by
  cases sv with
  | projIndex n k0 ld =>
    dsimp only [isHProj] at h
    cases hc : (Nat.beq n 18 && decide (k0 < 18) && isHLoad ld) with
    | false => rw [hc] at h; cases h
    | true =>
      rw [hc] at h; cases h
      have h1 := (Bool.and_eq_true _ _).mp hc
      have h2 := (Bool.and_eq_true _ _).mp h1.1
      have hn : n = 18 := Nat.eq_of_beq_eq_true h2.1
      have hlt : k < 18 := of_decide_eq_true h2.2
      have hld : ld = hLoadSv := isHLoad_eq h1.2
      subst hn; subst hld; exact ⟨hlt, rfl⟩
  | _ => cases h

private theorem isOffIdxK_eq {idx : SymValV2} {k : Nat} (h : isOffIdxK idx = some k) :
    k < 18 ∧ idx = offIdxSv k := by
  cases idx with
  | arg j =>
    cases j with
    | zero => cases h
    | succ j =>
      cases j with
      | succ _ => cases h
      | zero => cases h; exact ⟨by decide, rfl⟩
  | binOp op l r =>
    cases op <;> try cases h
    cases l with
    | arg j =>
      cases j with
      | zero => cases h
      | succ j =>
        cases j with
        | succ _ => cases h
        | zero =>
          cases r with
          | conc v =>
            cases v with
            | scalar sv =>
              rcases sv with ⟨w, s, bits⟩
              cases w <;> try cases h
              cases s <;> try cases h
              change (if bits.toNat < 18 && 0 < bits.toNat then some bits.toNat else none) = some k at h
              cases hc : (decide (bits.toNat < 18) && decide (0 < bits.toNat)) with
              | false => rw [ite_bool_false hc] at h; cases h
              | true =>
                rw [ite_bool_true hc] at h; cases h
                have hp := (Bool.and_eq_true _ _).mp hc
                have hlt : bits.toNat < 18 := of_decide_eq_true hp.1
                have hpos : 0 < bits.toNat := of_decide_eq_true hp.2
                have hBv : bits = BitVec.ofNat 128 bits.toNat := by
                  apply bitVec_eq_of_toNat_eq
                  rw [bv_toNat_ofNat_of_lt (Nat.lt_trans hlt (by decide))]
                refine ⟨hlt, ?_⟩
                cases hN : bits.toNat with
                | zero => omega
                | succ r =>
                  rw [hBv, hN]; rfl
            | _ => cases h
          | _ => cases h
    | _ => cases h
  | _ => cases h

private theorem isWriteHashMemK_eq :
    ∀ (fuel : Nat) (m : SymMemV2) (k : Nat), isWriteHashMemK fuel m = some k → k ≤ 18 ∧ m = writeHashMem k := by
  intro fuel
  induction fuel with
  | zero =>
    intro m k h
    cases m with
    | entry => cases h; exact ⟨by decide, rfl⟩
    | store _ _ _ _ => cases h
  | succ fuel ih =>
    intro m k h
    cases m with
    | entry => cases h; exact ⟨by decide, rfl⟩
    | store m ptr pt val =>
      cases ptr with
      | sliceDynElemPtr m' et' sl' idx' =>
        cases et' with
        | int w' s' =>
          cases w' <;> try (change none = some k at h; cases h)
          cases s' <;> try (change none = some k at h; cases h)
          cases sl' with
          | arg j0 =>
            cases j0 with
            | succ _ => change none = some k at h; cases h
            | zero =>
              cases pt with
              | int w s =>
                cases w <;> try (change none = some k at h; cases h)
                cases s <;> try (change none = some k at h; cases h)
                change (match isWriteHashMemK fuel m, isWriteHashMemK fuel m', isOffIdxK idx', isHProj val with
                  | some j, some j', some k0, some k' =>
                    if j == k0 && j' == k0 && k' == k0 then some (k0 + 1) else none
                  | _, _, _, _ => none) = some k at h
                cases hm : isWriteHashMemK fuel m with
                | none => rw [hm] at h; cases h
                | some j =>
                  rw [hm] at h
                  cases hm' : isWriteHashMemK fuel m' with
                  | none => rw [hm'] at h; cases h
                  | some j' =>
                    rw [hm'] at h
                    cases hi : isOffIdxK idx' with
                    | none => rw [hi] at h; cases h
                    | some k0 =>
                      rw [hi] at h
                      cases hv : isHProj val with
                      | none => rw [hv] at h; cases h
                      | some k' =>
                        rw [hv] at h
                        change (if j == k0 && j' == k0 && k' == k0 then some (k0 + 1) else none) = some k at h
                        cases hc : ((j == k0) && (j' == k0) && (k' == k0)) with
                        | false => rw [ite_bool_false hc] at h; cases h
                        | true =>
                          rw [ite_bool_true hc] at h; cases h
                          have h1 := (Bool.and_eq_true _ _).mp hc
                          have h2 := (Bool.and_eq_true _ _).mp h1.1
                          have hjk : j = k0 := Nat.eq_of_beq_eq_true h2.1
                          have hj'k : j' = k0 := Nat.eq_of_beq_eq_true h2.2
                          have hk'k : k' = k0 := Nat.eq_of_beq_eq_true h1.2
                          let ⟨_, hmEq⟩ := ih m j hm
                          let ⟨_, hm'Eq⟩ := ih m' j' hm'
                          let ⟨hLt, hIdxEq⟩ := isOffIdxK_eq hi
                          let ⟨_, hValEq⟩ := isHProj_eq hv
                          subst hjk; subst hj'k; subst hk'k
                          subst hmEq; subst hm'Eq; subst hIdxEq; subst hValEq
                          exact ⟨by omega, rfl⟩
              | _ => change none = some k at h; cases h
          | _ => change none = some k at h; cases h
        | _ => change none = some k at h; cases h
      | _ => change none = some k at h; cases h

private def writePrefix (dst : List UInt8) (off : Nat) (h : List UInt8) : Nat → List UInt8
  | 0 => dst
  | k + 1 => Spec.Model.listSet (writePrefix dst off h k) (off + k) (listGetD h k 0)

private theorem writePrefix_len (dst : List UInt8) (off : Nat) (h : List UInt8) :
    ∀ k, (writePrefix dst off h k).length = dst.length
  | 0 => rfl
  | k + 1 => (listSet_length_m _ _ _).trans (writePrefix_len dst off h k)

private theorem writePrefix_getD (dst : List UInt8) (off : Nat) (h : List UInt8) :
    ∀ k idx, idx < dst.length →
      listGetD (writePrefix dst off h k) idx 0 =
        if off ≤ idx ∧ idx < off + k then listGetD h (idx - off) 0 else listGetD dst idx 0
  | 0, idx, _ => by rw [Nat.add_zero, Proof.Common.ite_prop_false (by omega)]; rfl
  | k + 1, idx, hIdx => by
    dsimp only [writePrefix]
    cases hEq : decide (idx = off + k) with
    | true =>
      have hI : idx = off + k := of_decide_eq_true hEq
      subst hI
      rw [listGetD_listSet_eq 0 _ (off + k) _ (by rw [writePrefix_len]; exact hIdx),
          Proof.Common.ite_prop_true (by omega)]
      have hSub : off + k - off = k := by omega
      rw [hSub]
    | false =>
      have hNe : idx ≠ off + k := of_decide_eq_false hEq
      rw [listGetD_listSet_ne 0 _ (off + k) idx _ hNe, writePrefix_getD dst off h k idx hIdx]
      cases hIn : decide (off ≤ idx ∧ idx < off + k) with
      | true =>
        have hP := of_decide_eq_true hIn
        rw [Proof.Common.ite_prop_true hP, Proof.Common.ite_prop_true (by omega)]
      | false =>
        have hP := of_decide_eq_false hIn
        rw [Proof.Common.ite_prop_false hP, Proof.Common.ite_prop_false (by omega)]

private theorem listGetD_map_range {α : Type} (d : α) (f : Nat → α) :
    ∀ n i, i < n → listGetD ((List.range n).map f) i d = f i := by
  have hLoop : ∀ n acc i, i < n →
      listGetD ((List.range.loop n acc).map f) i d = f i := by
    intro n
    induction n with
    | zero => intro _ i hi; cases hi
    | succ m ih =>
      intro acc i hi
      dsimp only [List.range.loop]
      cases hLt : decide (i < m) with
      | true => exact ih (m :: acc) i (of_decide_eq_true hLt)
      | false =>
        have hEq : i = m := by have := of_decide_eq_false hLt; omega
        subst hEq
        have hPos : ∀ (k : Nat) (xs : List Nat),
            listGetD ((List.range.loop k (i :: xs)).map f) k d =
              listGetD ((List.range.loop k (i :: xs)).map f) k d := fun _ _ => rfl
        have hGen : ∀ (k : Nat) (xs : List Nat) (j : Nat),
            listGetD ((List.range.loop k xs).map f) (k + j) d = listGetD (xs.map f) j d := by
          intro k
          induction k with
          | zero => intro xs j; rw [Nat.zero_add]; rfl
          | succ r ihr =>
            intro xs j
            dsimp only [List.range.loop]
            have h1 : r + 1 + j = r + (j + 1) := by omega
            rw [h1, ihr (r :: xs) (j + 1)]; rfl
        have h0 := hGen i (i :: acc) 0
        rw [Nat.add_zero] at h0
        exact h0
  intro n i hi
  exact hLoop n [] i hi

private theorem list_map_range_len {α : Type} (f : Nat → α) (n : Nat) :
    ((List.range n).map f).length = n := by
  have hGen : ∀ k acc, ((List.range.loop k acc).map f).length = k + acc.length := by
    intro k
    induction k with
    | zero => intro acc; rw [Nat.zero_add]; dsimp only [List.range.loop]; induction acc with | nil => rfl | cons _ _ ih => change _ + 1 = _ + 1; rw [ih]
    | succ m ih =>
      intro acc; dsimp only [List.range.loop]; rw [ih (m :: acc)]; dsimp only [List.length]; omega
  have h0 := hGen n []
  dsimp only [List.length] at h0
  rw [Nat.add_zero] at h0; exact h0

private theorem writePrefix_18_eq_specWriteHash (dst : List UInt8) (off : Nat) (h : List UInt8)
    (hLe : off ≤ dst.length) (hGe : 18 ≤ dst.length - off) (_hHLen : h.length = 18) :
    writePrefix dst off h 18 = specWriteHash dst off h := by
  unfold specWriteHash
  have hGeN : N ≤ dst.length - off := hGe
  rw [decide_eq_true hLe, decide_eq_true hGeN, ite_bool_true (b := true && true) rfl]
  let f : Nat → UInt8 := fun idx =>
    if (decide (off ≤ idx) && decide (idx < off + N)) = true then listGetD h (idx - off) 0 else listGetD dst idx 0
  change writePrefix dst off h 18 = (List.range dst.length).map f
  apply list_eq_of_len_getD 0 _ _ (by rw [writePrefix_len, list_map_range_len])
  intro idx hIdx
  rw [writePrefix_len] at hIdx
  rw [writePrefix_getD dst off h 18 idx hIdx, listGetD_map_range 0 f dst.length idx hIdx]
  dsimp only [f]
  cases h1 : decide (off ≤ idx) with
  | false =>
    have h1' := of_decide_eq_false h1
    rw [Proof.Common.ite_prop_false (fun hp => h1' hp.1)]; rfl
  | true =>
    have h1' := of_decide_eq_true h1
    cases h2 : decide (idx < off + 18) with
    | true =>
      have h2' := of_decide_eq_true h2
      have h2N : decide (idx < off + N) = true := decide_eq_true h2'
      rw [h2N, Proof.Common.ite_prop_true ⟨h1', h2'⟩]; rfl
    | false =>
      have h2' := of_decide_eq_false h2
      have h2N : decide (idx < off + N) = false := decide_eq_false h2'
      rw [h2N, Proof.Common.ite_prop_false (fun hp => h2' hp.2)]; rfl

private theorem writeHash_verified (q : Query) (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    ∃ (dstPtr hPtr : PtrVal) (len : UInt64) (off : ScalarVal)
      (dst0 h : List UInt8) (cm1 : CallerMemory),
      q.args = [.slicePtr dstPtr len, .scalar off, .ptr hPtr] ∧
      readByteSlice q.callerMem dstPtr len.toNat = some dst0 ∧
      readByteArray q.callerMem N hPtr = some h ∧
      WellFormedV2 (entryProgForBody Captured.program 1) q ∧
      returnsExact Captured.program 1 q ⟨.unit, cm1⟩ ∧
      readByteSlice cm1 dstPtr len.toNat = some (specWriteHash dst0 off.bits.toNat h) ∧
      (∀ aid, dstPtr.allocId = some aid →
        untouchedOutside q.callerMem cm1 aid
          dstPtr.offsetBytes.toNat (dstPtr.offsetBytes.toNat + len.toNat)) := by
  have hArgTys : (Captured.body_1.locals.drop 1).take Captured.body_1.argumentCount = writeHashArgTys := rfl
  have hMatch : checkArgsMatchV2 q.args writeHashArgTys = true := by rw [← hArgTys]; exact hValid.2.1
  have hRefs0 : refsValidInMemList (entryMemoryWithCaller q.callerMem) writeHashArgTys q.args = true := by
    have hR := hValid.2.2.1; rw [hArgTys] at hR; exact hR
  rcases q with ⟨args, cm⟩
  cases args with | nil => cases hMatch | cons a0 r1 =>
  have hP0 := (Bool.and_eq_true _ _).mp hMatch
  cases r1 with | nil => cases hP0.2 | cons a1 r2 =>
  have hP1 := (Bool.and_eq_true _ _).mp hP0.2
  cases r2 with | nil => cases hP1.2 | cons a2 r3 =>
  have hP2 := (Bool.and_eq_true _ _).mp hP1.2
  cases r3 with | cons _ _ => cases hP2.2 | nil =>
  let ⟨dstPtr, len, hEqDst, _⟩ := checkValV2_slice_u8_inv hP0.1
  let ⟨offBits, hEqOff, hOffLt64, _⟩ := checkValV2_uint_inv hP1.1
  let ⟨hPtr, hEqH, _⟩ := checkValV2_ref_array_inv hP2.1
  subst hEqDst; subst hEqOff; subst hEqH
  have hR0 := (Bool.and_eq_true _ _).mp hRefs0
  have hR1 := (Bool.and_eq_true _ _).mp hR0.2
  have hR2 := (Bool.and_eq_true _ _).mp hR1.2
  let ⟨dst0, hDstInv⟩ := byteSliceInv_of_refValid hValid.1 hR0.1
  let ⟨h, _, _, hHLen, _, _, _, _, _, hReadH, hReadArrH⟩ := refValid_byteArray_inv (len := 18) (by decide) hR2.1
  have hReadDst0 : readByteSlice cm dstPtr len.toNat = some dst0 := readByteSlice_of_inv hDstInv
  let off : Nat := offBits.toNat
  have hOffLt64' : off < Nat.pow 2 64 := hOffLt64
  have hOffBv : offBits = BitVec.ofNat 128 off := by
    apply bitVec_eq_of_toNat_eq
    rw [bv_toNat_ofNat_of_lt (Nat.lt_trans hOffLt64 (by decide))]
  let qArgs : List Val := [.slicePtr dstPtr len, .scalar ⟨.isize, false, offBits⟩, .ptr hPtr]
  let base := entryMemoryWithCaller cm
  have hArg0 : (SymValV2.arg 0).evalFrom qArgs base = some (.slicePtr dstPtr len) := by
    rw [SymValV2.evalFrom_arg]; rfl
  have hArg1 : (SymValV2.arg 1).evalFrom qArgs base = some (usizeVal off) := by
    rw [SymValV2.evalFrom_arg]
    change some (Val.scalar ⟨.isize, false, offBits⟩) = some (Val.scalar ⟨.isize, false, BitVec.ofNat 128 off⟩)
    rw [hOffBv]
  have hArg2 : (SymValV2.arg 2).evalFrom qArgs base = some (.ptr hPtr) := by
    rw [SymValV2.evalFrom_arg]; rfl
  have hLenEv : (SymValV2.sliceLen (.arg 0)).evalFrom qArgs base = some (usizeVal len.toNat) :=
    eval_sliceLen hArg0
  have hLdHEv : hLoadSv.evalFrom qArgs base = some (bytesVal h) := by
    rw [SymValV2.evalFrom_load]; change valLoadMem? base (.array tyU8 18) (.ptr hPtr) = _; unfold valLoadMem?; dsimp only; rw [hReadH]
  have hProjHEv : ∀ k, k < 18 → (SymValV2.projIndex 18 k hLoadSv).evalFrom qArgs base =
      some (byteVal (listGetD h k 0)) := fun k hk => eval_projIndex_bytesVal hLdHEv hHLen hk
  have hLenLt64 : len.toNat < Nat.pow 2 64 := Proof.Common.u64_toNat_lt len
  have hLenIsize : len.toNat < isizeMaxBytes := hDstInv.2.1
  have hDstLen : dst0.length = len.toNat := hDstInv.1
  -- Build final memory `cm1` and intermediate store chain when in bounds
  have hChain : off ≤ len.toNat ∧ 18 ≤ len.toNat - off →
      ∃ aid, dstPtr.allocId = some aid ∧
      ∀ k, k ≤ 18 →
        ∃ mk, (writeHashMem k).evalFrom qArgs base = some mk ∧
          mk.allocations.map Allocation.allocId = cm.allocations.map Allocation.allocId ∧
          ByteSliceInv mk true dstPtr len (writePrefix dst0 off h k) ∧
          untouchedOutside cm ⟨mk.allocations⟩ aid
            (dstPtr.offsetBytes.toNat + off) (dstPtr.offsetBytes.toNat + off + k) := by
    intro hInB
    let ⟨aid, hAid, _, _, _, _, _, _⟩ := byteSliceInv_elemPtr_load hDstInv (by omega : off < len.toNat)
    refine ⟨aid, hAid, ?_⟩
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨base, rfl, rfl, hDstInv, untouchedOutside_refl cm aid _ _⟩
    | succ k ih =>
      intro hk
      let ⟨mk, hMkEv, hMkIds, hMkInv, hMkU⟩ := ih (by omega)
      have hKLt : k < 18 := by omega
      have hOffKLt : off + k < len.toNat := by omega
      let ⟨aid', hAid', _, _, _, hDyn, _, _⟩ := byteSliceInv_elemPtr_load hMkInv hOffKLt
      rw [hAid] at hAid'; cases hAid'
      let ⟨mk1, aid'', hAid'', _, hStore, hIdsStep, hInv1, hUStep, _⟩ :=
        byteSliceInv_store (listGetD h k 0) hMkInv hOffKLt
      rw [hAid] at hAid''; cases hAid''
      have hIdxEv : (offIdxSv k).evalFrom qArgs base = some (usizeVal (off + k)) := by
        cases k with
        | zero => rw [Nat.add_zero]; exact hArg1
        | succ r =>
          have hI : isizeMaxBytes = Nat.pow 2 63 := rfl
          have h63 : Nat.pow 2 63 < Nat.pow 2 64 := by decide
          exact eval_usize_add hArg1 (SymValV2.evalFrom_conc qArgs base (usizeVal (r + 1))) (by omega)
      have hPtrEv : (SymValV2.sliceDynElemPtr (writeHashMem k) tyU8 (.arg 0) (offIdxSv k)).evalFrom qArgs base =
          some (.ptr ⟨some aid, UInt64.ofNat (dstPtr.offsetBytes.toNat + (off + k)), .isize⟩) := by
        rw [SymValV2.evalFrom_sliceDynElemPtr, hMkEv, hArg0, hIdxEv]; exact hDyn
      have hMk1Ev : (writeHashMem (k + 1)).evalFrom qArgs base = some mk1 := by
        rw [SymMemV2.evalFrom_store, hMkEv, hPtrEv, hProjHEv k hKLt]; exact hStore
      have hMk1U : untouchedOutside cm ⟨mk1.allocations⟩ aid
          (dstPtr.offsetBytes.toNat + off) (dstPtr.offsetBytes.toNat + off + (k + 1)) :=
        untouchedOutside_trans
          (untouchedOutside_widen (Nat.le_refl _) (by omega) hMkU)
          (untouchedOutside_widen (by omega) (by omega) hUStep)
      exact ⟨mk1, hMk1Ev, hIdsStep.trans hMkIds, hInv1, hMk1U⟩
  -- Pick `cm1` by deciding whether in bounds
  have hExFinal : ∃ cm1 : CallerMemory,
      (off ≤ len.toNat ∧ 18 ≤ len.toNat - off →
        ∃ m18, (writeHashMem 18).evalFrom qArgs base = some m18 ∧
          extractCallerMemory cm m18 = cm1) ∧
      (¬ (off ≤ len.toNat ∧ 18 ≤ len.toNat - off) → cm1 = cm) ∧
      readByteSlice cm1 dstPtr len.toNat = some (specWriteHash dst0 off h) ∧
      (∀ aid, dstPtr.allocId = some aid →
        untouchedOutside cm cm1 aid dstPtr.offsetBytes.toNat (dstPtr.offsetBytes.toNat + len.toNat)) := by
    cases hDec : decide (off ≤ len.toNat ∧ 18 ≤ len.toNat - off) with
    | false =>
      have hNot := of_decide_eq_false hDec
      have hSpecNo : specWriteHash dst0 off h = dst0 := by
        unfold specWriteHash; rw [hDstLen]
        cases h1 : decide (off ≤ len.toNat) with
        | false => rfl
        | true =>
          have h1' := of_decide_eq_true h1
          rw [decide_eq_false (fun (h2 : N ≤ len.toNat - off) => hNot ⟨h1', h2⟩)]; rfl
      exact ⟨cm, fun hIn => False.elim (hNot hIn), fun _ => rfl,
        by rw [hSpecNo]; exact hReadDst0,
        fun aid _ => untouchedOutside_refl cm aid _ _⟩
    | true =>
      have hIn := of_decide_eq_true hDec
      let ⟨aid, hAid, hAllK⟩ := hChain hIn
      let ⟨m18, hM18Ev, hM18Ids, hM18Inv, hM18U⟩ := hAllK 18 (Nat.le_refl 18)
      let cm1 : CallerMemory := ⟨m18.allocations⟩
      have hExt : extractCallerMemory cm m18 = cm1 :=
        extractCallerMemory_of_same_allocIds hValid.1 hM18Ids
      have hRead1 : readByteSlice cm1 dstPtr len.toNat = some (specWriteHash dst0 off h) := by
        rw [← writePrefix_18_eq_specWriteHash dst0 off h (by rw [hDstLen]; exact hIn.1) (by rw [hDstLen]; exact hIn.2) hHLen]
        exact readByteSlice_of_inv (cm := cm1) hM18Inv
      refine ⟨cm1, fun _ => ⟨m18, hM18Ev, hExt⟩, fun hN => False.elim (hN hIn), hRead1, ?_⟩
      intro aid' hAid'; rw [hAid] at hAid'; cases hAid'
      exact untouchedOutside_widen (by omega) (by omega) hM18U
  let ⟨cm1, hCm1In, hCm1Out, hRead1, hUntouched⟩ := hExFinal
  refine ⟨dstPtr, hPtr, len, ⟨.isize, false, offBits⟩, dst0, h, cm1,
    rfl, hReadDst0, hReadArrH, ?_⟩
  let H : List Bool → Prop := fun path => path = [true, true] → off ≤ len.toNat ∧ 18 ≤ len.toNat - off
  have hObs : ∀ path o, H path → writeHashObsChk path o = true → symObligationHoldsV2From qArgs base o := by
    intro path o hH hChk
    have hI63 : isizeMaxBytes = Nat.pow 2 63 := rfl
    have h63 : Nat.pow 2 63 < Nat.pow 2 64 := by decide
    cases o with
    | reborrowValid m rm pt sv =>
      cases rm with
      | shared =>
        cases m <;> try (change false = true at hChk; cases hChk)
        cases pt with
        | slice et =>
          cases et with
          | int w s =>
            cases w <;> try (change false = true at hChk; cases hChk)
            cases s <;> try (change false = true at hChk; cases hChk)
            cases sv with
            | arg j =>
              cases j with
              | succ _ => change false = true at hChk; cases hChk
              | zero =>
                exact ⟨base, .slicePtr dstPtr len, rfl, hArg0, refValidInMem_shared_of_byteSliceInv hDstInv⟩
            | _ => change false = true at hChk; cases hChk
          | _ => change false = true at hChk; cases hChk
        | _ => change false = true at hChk; cases hChk
      | «mut» =>
        cases pt with
        | slice et =>
          cases et with
          | int w s =>
            cases w <;> try (change false = true at hChk; cases hChk)
            cases s <;> try (change false = true at hChk; cases hChk)
            cases sv with
            | arg j =>
              cases j with
              | succ _ => change false = true at hChk; cases hChk
              | zero =>
                have hP := (Bool.and_eq_true _ _).mp hChk
                have hInB := hH (beq_iff_eq.mp hP.1)
                cases hK : isWriteHashMemK 20 m with
                | none => rw [hK] at hP; cases hP.2
                | some k =>
                  let ⟨hKLe, hMEq⟩ := isWriteHashMemK_eq 20 m k hK
                  let ⟨_, _, hAllK⟩ := hChain hInB
                  let ⟨mk, hMkEv, _, hMkInv, _⟩ := hAllK k hKLe
                  rw [hMEq]
                  exact ⟨mk, .slicePtr dstPtr len, hMkEv, hArg0, refValidInMem_mut_of_byteSliceInv hMkInv⟩
            | _ => change false = true at hChk; cases hChk
          | _ => change false = true at hChk; cases hChk
        | _ => change false = true at hChk; cases hChk
    | readable m ptr' pt =>
      cases m <;> try (change false = true at hChk; cases hChk)
      cases ptr' with
      | arg j =>
        cases j with
        | zero => change false = true at hChk; cases hChk
        | succ j =>
          cases j with
          | zero => change false = true at hChk; cases hChk
          | succ j =>
            cases j with
            | succ _ => change false = true at hChk; cases hChk
            | zero =>
              cases pt with
              | array et n =>
                cases et with
                | int w s =>
                  cases w <;> try (change false = true at hChk; cases hChk)
                  cases s <;> try (change false = true at hChk; cases hChk)
                  change (path == [true, true] && Nat.beq n 18) = true at hChk
                  have hP := (Bool.and_eq_true _ _).mp hChk
                  have h18 : n = 18 := Nat.eq_of_beq_eq_true hP.2
                  subst h18
                  exact ⟨base, hPtr, bytesVal h, rfl, hArg2, hReadH⟩
                | _ => change false = true at hChk; cases hChk
              | _ => change false = true at hChk; cases hChk
      | _ => change false = true at hChk; cases hChk
    | sliceDynElemValid m et sl idx =>
      cases et with
      | int w s =>
        cases w <;> try (change false = true at hChk; cases hChk)
        cases s <;> try (change false = true at hChk; cases hChk)
        cases sl with
        | arg j =>
          cases j with
          | succ _ => change false = true at hChk; cases hChk
          | zero =>
            change (if path == [true, true] then
              match isWriteHashMemK 20 m, isOffIdxK idx with
              | some j, some k => j == k && decide (k < 18)
              | _, _ => false
            else false) = true at hChk
            cases hPath : (path == [true, true]) with
            | false => rw [ite_bool_false hPath] at hChk; cases hChk
            | true =>
              rw [ite_bool_true hPath] at hChk
              have hInB := hH (beq_iff_eq.mp hPath)
              cases hM : isWriteHashMemK 20 m with
              | none => rw [hM] at hChk; cases hChk
              | some jm =>
                rw [hM] at hChk
                cases hI : isOffIdxK idx with
                | none => rw [hI] at hChk; cases hChk
                | some ki =>
                  rw [hI] at hChk
                  have hP := (Bool.and_eq_true _ _).mp hChk
                  have hEqJ : jm = ki := Nat.eq_of_beq_eq_true hP.1
                  subst hEqJ
                  let ⟨hKLt, hIdxEq⟩ := isOffIdxK_eq hI
                  let ⟨hKLe, hMEq⟩ := isWriteHashMemK_eq 20 m jm hM
                  let ⟨_, hIdxEv⟩ := isOffIdxK_eval hArg1 hInB hLenIsize hI
                  let ⟨_, _, hAllK⟩ := hChain hInB
                  let ⟨mk, hMkEv, _, hMkInv, _⟩ := hAllK jm hKLe
                  let ⟨aid, _, _, hAddr, hOffBlt, _, _, _⟩ := byteSliceInv_elemPtr_load hMkInv (by omega : off + jm < len.toNat)
                  have hNatEq : (BitVec.ofNat 128 (off + jm)).toNat = off + jm :=
                    bv_toNat_ofNat_of_lt (Nat.lt_trans (by omega : off + jm < Nat.pow 2 64) (by decide))
                  rw [hMEq]
                  refine ⟨mk, dstPtr, len, ⟨.isize, false, BitVec.ofNat 128 (off + jm)⟩, aid,
                    dstPtr.offsetBytes.toNat + (off + jm), hMkEv, hArg0, hIdxEv, rfl, rfl, ?_, hOffBlt⟩
                  rw [hNatEq]; exact hAddr
        | _ => change false = true at hChk; cases hChk
      | _ => change false = true at hChk; cases hChk
    | writable m ptr' pt val =>
      cases ptr' with
      | sliceDynElemPtr m' et' sl' idx' =>
        cases et' with
        | int w' s' =>
          cases w' <;> try (change false = true at hChk; cases hChk)
          cases s' <;> try (change false = true at hChk; cases hChk)
          cases sl' with
          | arg j =>
            cases j with
            | succ _ => change false = true at hChk; cases hChk
            | zero =>
              cases pt with
              | int w s =>
                cases w <;> try (change false = true at hChk; cases hChk)
                cases s <;> try (change false = true at hChk; cases hChk)
                change (if path == [true, true] then
                  match isWriteHashMemK 20 m, isWriteHashMemK 20 m', isOffIdxK idx', isHProj val with
                  | some j, some j', some k, some k' => j == k && j' == k && k' == k
                  | _, _, _, _ => false
                else false) = true at hChk
                cases hPath : (path == [true, true]) with
                | false => rw [ite_bool_false hPath] at hChk; cases hChk
                | true =>
                  rw [ite_bool_true hPath] at hChk
                  have hInB := hH (beq_iff_eq.mp hPath)
                  cases hM : isWriteHashMemK 20 m with
                  | none => rw [hM] at hChk; cases hChk
                  | some jm =>
                    rw [hM] at hChk
                    cases hM' : isWriteHashMemK 20 m' with
                    | none => rw [hM'] at hChk; cases hChk
                    | some jm' =>
                      rw [hM'] at hChk
                      cases hI : isOffIdxK idx' with
                      | none => rw [hI] at hChk; cases hChk
                      | some ki =>
                        rw [hI] at hChk
                        cases hV : isHProj val with
                        | none => rw [hV] at hChk; cases hChk
                        | some kv =>
                          rw [hV] at hChk
                          change ((jm == ki) && (jm' == ki) && (kv == ki)) = true at hChk
                          have h1 := (Bool.and_eq_true _ _).mp hChk
                          have h2 := (Bool.and_eq_true _ _).mp h1.1
                          have hEq1 : jm = ki := Nat.eq_of_beq_eq_true h2.1
                          have hEq2 : jm' = ki := Nat.eq_of_beq_eq_true h2.2
                          have hEq3 : kv = ki := Nat.eq_of_beq_eq_true h1.2
                          let ⟨hKLt, hValEq⟩ := isHProj_eq hV
                          let ⟨_, hMEq⟩ := isWriteHashMemK_eq 20 m jm hM
                          let ⟨_, hM'Eq⟩ := isWriteHashMemK_eq 20 m' jm' hM'
                          let ⟨_, hIdxEv⟩ := isOffIdxK_eval hArg1 hInB hLenIsize hI
                          rw [hEq1] at hMEq
                          rw [hEq2] at hM'Eq
                          rw [hEq3] at hKLt hValEq
                          let ⟨_, _, hAllK⟩ := hChain hInB
                          let ⟨mk, hMkEv, _, hMkInv, _⟩ := hAllK ki (by omega)
                          let ⟨aid, hAid, _, _, _, hDyn, _, _⟩ := byteSliceInv_elemPtr_load hMkInv (by omega : off + ki < len.toNat)
                          let ⟨mk1, aid', hAid', hWrPtr, _, _, _, _, _⟩ :=
                            byteSliceInv_store (listGetD h ki 0) hMkInv (by omega : off + ki < len.toNat)
                          rw [hAid] at hAid'; cases hAid'
                          rw [hMEq, hM'Eq, hValEq]
                          have hPtrEv : (SymValV2.sliceDynElemPtr (writeHashMem ki) tyU8 (.arg 0) idx').evalFrom qArgs base =
                              some (.ptr ⟨some aid, UInt64.ofNat (dstPtr.offsetBytes.toNat + (off + ki)), .isize⟩) := by
                            rw [SymValV2.evalFrom_sliceDynElemPtr, hMkEv, hArg0, hIdxEv]; exact hDyn
                          exact ⟨mk, _, byteVal (listGetD h ki 0), mk1, hMkEv, hPtrEv,
                            hProjHEv ki hKLt, checkValV2_byteVal _, hWrPtr⟩
              | _ => change false = true at hChk; cases hChk
          | _ => change false = true at hChk; cases hChk
        | _ => change false = true at hChk; cases hChk
      | _ => change false = true at hChk; cases hChk
    | checkVal sv ty =>
      have hExtra : writeHashCheckValExtra path sv ty = true →
          symObligationHoldsV2From qArgs base (.checkVal sv ty) := by
        intro hEx
        unfold writeHashCheckValExtra at hEx
        cases hPath : (path == [true, true]) with
        | false => rw [ite_bool_false hPath] at hEx; cases hEx
        | true =>
          rw [ite_bool_true hPath] at hEx
          cases ty with
          | array et n =>
            cases et with
            | int w s =>
              cases w <;> try (change false = true at hEx; cases hEx)
              cases s <;> try (change false = true at hEx; cases hEx)
              have hP := (Bool.and_eq_true _ _).mp hEx
              have h18 : n = 18 := Nat.eq_of_beq_eq_true hP.1
              have hLd := isHLoad_eq hP.2
              subst h18; subst hLd
              have hChkH : checkValV2 (bytesVal h) (.array tyU8 18) = true := by
                have hc := checkValV2_bytesVal h; rw [hHLen] at hc; exact hc
              exact ⟨bytesVal h, hLdHEv, hChkH⟩
            | _ => change false = true at hEx; cases hEx
          | int w s =>
            cases w <;> try (change false = true at hEx; cases hEx)
            cases s <;> try (change false = true at hEx; cases hEx)
            cases hV : isHProj sv with
            | none => change (isHProj sv).isSome = true at hEx; rw [hV] at hEx; cases hEx
            | some k =>
              let ⟨hKLt, hValEq⟩ := isHProj_eq hV
              subst hValEq
              exact ⟨byteVal (listGetD h k 0), hProjHEv k hKLt, checkValV2_byteVal _⟩
          | _ => change false = true at hEx; cases hEx
      dsimp only [writeHashObsChk] at hChk
      cases hInf : symInferTy writeHashArgTys sv with
      | some ty' =>
        rw [hInf] at hChk
        change (if symTyCompat ty' ty then true else writeHashCheckValExtra path sv ty) = true at hChk
        cases hComp : symTyCompat ty' ty with
        | true =>
          let ⟨v, hEv, hC⟩ := symInferTy_sound (base := base) hMatch hInf
          exact ⟨v, hEv, checkValV2_of_symTyCompat hC hComp⟩
        | false =>
          rw [ite_bool_false hComp] at hChk
          exact hExtra hChk
      | none =>
        rw [hInf] at hChk
        exact hExtra hChk
    | _ => change false = true at hChk; cases hChk
  let post : TerminalOut → Prop := fun o => o = .returned ⟨.unit, cm1⟩
  have hOutRet : ∀ path, H path → ¬ (off ≤ len.toNat ∧ 18 ≤ len.toNat - off) →
      SymTreeHoldsPath (entryProgForBody Captured.program 1) ⟨qArgs, cm⟩ base post
        (fun _ _ _ => False) (fun _ _ _ _ _ _ => False) H (.ret .unit (.conc .unit) [] .entry) path := by
    intro path hHp hNotIn
    refine ⟨hHp, base, .unit, rfl, rfl, rfl, rfl, ?_⟩
    dsimp only [post]; rw [extractCallerMemory_entry cm hValid.1, hCm1Out hNotIn]
  have hStripped : SymTreeHoldsPath (entryProgForBody Captured.program 1) ⟨qArgs, cm⟩ base post
      (fun _ _ _ => False) (fun _ _ _ _ _ _ => False) H writeHashExpectedTree [] := by
    refine ⟨(fun h => by cases h), decide (off ≤ len.toNat),
      eval_usize_le hArg1 hLenEv hOffLt64' hLenLt64, ?_, ?_⟩
    · intro hF
      exact hOutRet [false] (fun h => by cases h) (fun h => by have := of_decide_eq_false hF; exact this h.1)
    · intro hT
      have hLe : off ≤ len.toNat := of_decide_eq_true hT
      have hSubEv : (SymValV2.binOp .sub (.sliceLen (.arg 0)) (.arg 1)).evalFrom qArgs base =
          some (usizeVal (len.toNat - off)) := eval_usize_sub hLenEv hArg1 hLenLt64 hLe
      have hGeEv : (SymValV2.binOp .ge (.binOp .sub (.sliceLen (.arg 0)) (.arg 1)) (.conc (usizeVal 18))).evalFrom qArgs base =
          some (.bool (decide (18 ≤ len.toNat - off))) :=
        eval_usize_ge hSubEv (SymValV2.evalFrom_conc qArgs base (usizeVal 18)) (by omega) (by decide)
      refine ⟨(fun h => by cases h), decide (18 ≤ len.toNat - off), hGeEv, ?_, ?_⟩
      · intro hF2
        exact hOutRet [true, false] (fun h => by cases h)
          (fun h => by have := of_decide_eq_false hF2; exact this h.2)
      · intro hT2
        have hGe : 18 ≤ len.toNat - off := of_decide_eq_true hT2
        have hInB : off ≤ len.toNat ∧ 18 ≤ len.toNat - off := ⟨hLe, hGe⟩
        have hHtt : H [true, true] := fun _ => hInB
        have hI : isizeMaxBytes = Nat.pow 2 63 := rfl
        have h63 : Nat.pow 2 63 < Nat.pow 2 64 := by decide
        have hAssertStep : ∀ (n : Nat) (leaf : SymTreeV2), n ≤ 18 →
            SymTreeHoldsPath (entryProgForBody Captured.program 1) ⟨qArgs, cm⟩ base post
              (fun _ _ _ => False) (fun _ _ _ _ _ _ => False) H leaf [true, true] →
            SymTreeHoldsPath (entryProgForBody Captured.program 1) ⟨qArgs, cm⟩ base post
              (fun _ _ _ => False) (fun _ _ _ _ _ _ => False) H (writeHashAsserts n leaf) [true, true] := by
          intro n
          induction n with
          | zero => intro leaf _ hL; exact hL
          | succ m ih =>
            intro leaf hm hL
            apply ih _ (by omega)
            have hIdxM : (offIdxSv m).evalFrom qArgs base = some (usizeVal (off + m)) := by
              cases m with
              | zero => rw [Nat.add_zero]; exact hArg1
              | succ r =>
                exact eval_usize_add hArg1 (SymValV2.evalFrom_conc qArgs base (usizeVal (r + 1))) (by omega)
            have hLtM : (SymValV2.binOp .lt (offIdxSv m) (.sliceLen (.arg 0))).evalFrom qArgs base =
                some (.bool true) := by
              rw [eval_usize_lt hIdxM hLenEv (by omega) hLenLt64,
                  decide_eq_true (by omega)]
            exact ⟨hHtt, hLtM, hL⟩
        change SymTreeHoldsPath (entryProgForBody Captured.program 1) ⟨qArgs, cm⟩ base post
          (fun _ _ _ => False) (fun _ _ _ _ _ _ => False) H
          (writeHashAsserts 18 (.ret .unit (.conc .unit) [] (writeHashMem 18)))
          [true, true]
        apply hAssertStep 18 _ (Nat.le_refl 18)
        let ⟨m18, hM18Ev, hM18Ext⟩ := hCm1In hInB
        exact ⟨hHtt, m18, .unit, hM18Ev, rfl, rfl, rfl, by dsimp only [post]; rw [hM18Ext]⟩
  let ⟨t, hExec, hHolds⟩ := symTreeSummaryAt_sound writeHash_summary hObs hStripped
  let ⟨_, _, hInit, hWp⟩ := symExecV2_entry_wpUntilOkV2
    (p := Captured.program) (defId := 1) (body := Captured.body_1) (q := ⟨qArgs, cm⟩)
    (cuts := {}) (fuel := 400) (stop := fun _ => False) (post := post)
    (onCutBlock := fun _ _ _ => False) (onCutCall := fun _ _ _ _ _ _ => False)
    rfl writeHash_admitted hValid rfl
    (fun k hk => by
      dsimp only [Captured.body_1] at hk
      cases k with | zero => exact ⟨_, rfl⟩ | succ k =>
      cases k with | zero => exact ⟨_, rfl⟩ | succ k =>
      cases k with | zero => exact ⟨_, rfl⟩ | succ _ => omega)
    hExec (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h) hHolds
  let ⟨hSat, hNdiv, hBeh⟩ := wellFormed_and_spec_of_wpUntilV2 hInit hWp (fun _ h => False.elim h)
  let ⟨out, hBOut, hEqOut⟩ := hBeh
  subst hEqOut
  exact ⟨hSat.1, ⟨hNdiv, hBOut, hSat⟩, hRead1, hUntouched⟩

/-! ## Top-Level Unit Verification Theorem -/

set_option maxRecDepth 4096 in
private theorem program_no_unsafe_call : programHasUnsafeCallV2 Captured.program = false := rfl

private theorem program_unique_ids : bodiesHaveUniqueIdentities Captured.program.bodies = true := rfl

private theorem readHash_wf : ∀ q, ValidEntryArgsV2 Captured.body_0 q →
    WellFormedV2 (entryProgForBody Captured.program 0) q := fun q hV => by
  rcases readHash_verified q hV with ⟨_, _, _, _, _, _, hWf, _⟩; exact hWf

private theorem writeHash_wf : ∀ q, ValidEntryArgsV2 Captured.body_1 q →
    WellFormedV2 (entryProgForBody Captured.program 1) q := fun q hV => by
  rcases writeHash_verified q hV with ⟨_, _, _, _, _, _, _, _, _, _, hWf, _, _, _⟩; exact hWf

private theorem concat_wf : ∀ q, ValidEntryArgsV2 Captured.body_2 q →
    WellFormedV2 (entryProgForBody Captured.program 2) q := fun q hV => by
  rcases concat_verified q hV with ⟨_, _, _, _, _, hWf, _⟩; exact hWf

private theorem hashesEq_wf : ∀ q, ValidEntryArgsV2 Captured.body_3 q →
    WellFormedV2 (entryProgForBody Captured.program 3) q := fun q hV => by
  rcases hashesEq_verified q hV with ⟨_, _, _, _, _, hWf, _⟩; exact hWf

private theorem fromBytes_wf : ∀ q, ValidEntryArgsV2 Captured.body_4 q →
    WellFormedV2 (entryProgForBody Captured.program 4) q := fun q hV => by
  rcases fromBytes_verified q hV with ⟨_, _, _, _, hWf, _⟩; exact hWf

private theorem toBytes_wf : ∀ q, ValidEntryArgsV2 Captured.body_5 q →
    WellFormedV2 (entryProgForBody Captured.program 5) q := fun q hV => by
  rcases toBytes_verified q hV with ⟨_, _, _, _, _, _, _, hWf, _⟩; exact hWf

public theorem verify : Expected.claim := by
  unfold Expected.claim UnitTheoremV2 ProgramVerifiedV2 BodyVerifiedWithCallSafetyV2
  rw [program_no_unsafe_call]
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl, program_unique_ids, ?_, ?_⟩
  · intro defId body hGet
    cases defId with
    | zero =>
      have hEq : body = Captured.body_0 := Option.some.inj hGet.symm; subst hEq
      exact bodyVerifiedV2_of_wf hGet readHash_admitted readHash_wf
    | succ d1 => cases d1 with
    | zero =>
      have hEq : body = Captured.body_1 := Option.some.inj hGet.symm; subst hEq
      exact bodyVerifiedV2_of_wf hGet writeHash_admitted writeHash_wf
    | succ d2 => cases d2 with
    | zero =>
      have hEq : body = Captured.body_2 := Option.some.inj hGet.symm; subst hEq
      exact bodyVerifiedV2_of_wf hGet concat_admitted concat_wf
    | succ d3 => cases d3 with
    | zero =>
      have hEq : body = Captured.body_3 := Option.some.inj hGet.symm; subst hEq
      exact bodyVerifiedV2_of_wf hGet hashesEq_admitted hashesEq_wf
    | succ d4 => cases d4 with
    | zero =>
      have hEq : body = Captured.body_4 := Option.some.inj hGet.symm; subst hEq
      exact bodyVerifiedV2_of_wf hGet fromBytes_admitted fromBytes_wf
    | succ d5 => cases d5 with
    | zero =>
      have hEq : body = Captured.body_5 := Option.some.inj hGet.symm; subst hEq
      exact bodyVerifiedV2_of_wf hGet toBytes_admitted toBytes_wf
    | succ _ => change none = some body at hGet; cases hGet
  · refine ⟨⟨4, Captured.body_4, rfl, rfl, fun q hV => ?_⟩,
            ⟨5, Captured.body_5, rfl, rfl, fun q hV => ?_⟩,
            ⟨2, Captured.body_2, rfl, rfl, fun q hV => ?_⟩,
            ⟨3, Captured.body_3, rfl, rfl, fun q hV => ?_⟩,
            ⟨0, Captured.body_0, rfl, rfl, fun q hV => ?_⟩,
            ⟨1, Captured.body_1, rfl, rfl, fun q hV => ?_⟩⟩
    · rcases fromBytes_verified q hV with ⟨pkPtr, pk, hArgs, hRd, _, hRet⟩
      exact ⟨pkPtr, pk, hArgs, hRd, hRet⟩
    · rcases toBytes_verified q hV with ⟨vkPtr, pubSeed, root, hArgs, hLd, hLp, hLr, _, hRet⟩
      exact ⟨vkPtr, pubSeed, root, hArgs, hLd, hLp, hLr, hRet⟩
    · rcases concat_verified q hV with ⟨left, right, hArgs, hL, hR, _, hRet⟩
      exact ⟨left, right, hArgs, hL, hR, hRet⟩
    · rcases hashesEq_verified q hV with ⟨a, b, hArgs, hA, hB, _, hRet⟩
      exact ⟨a, b, hArgs, hA, hB, hRet⟩
    · rcases readHash_verified q hV with ⟨ptr, len, off, bs, hArgs, hRd, _, hRet⟩
      exact ⟨ptr, len, off, bs, hArgs, hRd, hRet⟩
    · rcases writeHash_verified q hV with ⟨dstPtr, hPtr, len, off, dst0, h, cm1, hArgs, hRdD, hRdH, _, hRet, hRd1, hU⟩
      exact ⟨dstPtr, hPtr, len, off, dst0, h, cm1, hArgs, hRdD, hRdH, hRet, hRd1, hU⟩

end Proof

end
