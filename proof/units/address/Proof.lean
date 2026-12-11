module
prelude
public import Expected
import Proof.Common

public section

/-!
# Proof: Addresses and Hypertree Positions (`units/address`)

Proves total correctness, memory safety, and exact equivalence to `Spec.Model`
for:
- `hash::adrs` (`Captured.body_0`)
- `hash::Position::<'_>::adrs` (`Captured.body_1`)
- `verify::position_coords` (`Captured.body_2`)
- `verify::position` (`Captured.body_3`)
-/

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Spec.Model
open Anneal.InitLemmas Anneal.MirWp Anneal.MirSymExec.V2 Anneal.LoopInvV2 Anneal.CallSummaryV2 Anneal.SccSharding
open Proof.Common

/-! ## Body 0: `hash::adrs` -/

private abbrev adrsArgTys : List MirTy :=
  [tyUsize, tyUsize, tyU8, tyUsize, tyUsize, tyUsize]

private abbrev adrsTreeBytes : SymValV2 :=
  .intToBytes .big .i64 false (.intCast tyU64 (.arg 1))
private abbrev adrsKeyBytes : SymValV2 :=
  .intToBytes .big .i32 false (.intCast tyU32 (.arg 3))
private abbrev adrsW2Bytes : SymValV2 :=
  .intToBytes .big .i32 false (.intCast tyU32 (.arg 4))
private abbrev adrsW3Bytes : SymValV2 :=
  .intToBytes .big .i32 false (.intCast tyU32 (.arg 5))

private abbrev adrsRetElems : List SymValV2 :=
  [ .intCast tyU8 (.arg 0),
    .projIndex 8 0 adrsTreeBytes, .projIndex 8 1 adrsTreeBytes,
    .projIndex 8 2 adrsTreeBytes, .projIndex 8 3 adrsTreeBytes,
    .projIndex 8 4 adrsTreeBytes, .projIndex 8 5 adrsTreeBytes,
    .projIndex 8 6 adrsTreeBytes, .projIndex 8 7 adrsTreeBytes,
    .arg 2,
    .projIndex 4 0 adrsKeyBytes, .projIndex 4 1 adrsKeyBytes,
    .projIndex 4 2 adrsKeyBytes, .projIndex 4 3 adrsKeyBytes,
    .projIndex 4 0 adrsW2Bytes, .projIndex 4 1 adrsW2Bytes,
    .projIndex 4 2 adrsW2Bytes, .projIndex 4 3 adrsW2Bytes,
    .projIndex 4 0 adrsW3Bytes, .projIndex 4 1 adrsW3Bytes,
    .projIndex 4 2 adrsW3Bytes, .projIndex 4 3 adrsW3Bytes ]

private abbrev adrsRetCuts : SymCutConfigV2 := ⟨[], [], [(4, 101)]⟩

private noncomputable def adrsCutFrame : SymFrameV2 :=
  match symExecTreeV2 Captured.body_0 adrsRetCuts 256 (initSymFrameV2 0 Captured.body_0) [] with
  | .ok (.cutBlock 4 fr _) => fr
  | _ => initSymFrameV2 0 Captured.body_0

private noncomputable def adrsCutObs : List SymObligationV2 :=
  match symExecTreeV2 Captured.body_0 adrsRetCuts 256 (initSymFrameV2 0 Captured.body_0) [] with
  | .ok (.cutBlock 4 _ obs) => obs
  | _ => []

set_option maxRecDepth 2048 in
private theorem adrs_cut_tree :
    symExecTreeV2 Captured.body_0 adrsRetCuts 256 (initSymFrameV2 0 Captured.body_0) [] =
      .ok (.cutBlock 4 adrsCutFrame adrsCutObs) := rfl

set_option maxRecDepth 2048 in
private theorem adrs_cut_obs_ok :
    symObsCheckValOnly adrsArgTys adrsCutObs = true := rfl

set_option maxRecDepth 2048 in
private theorem adrs_cut_meta :
    adrsCutFrame.defId = 0 ∧
    adrsCutFrame.blockIdx = 4 ∧
    adrsCutFrame.stmtIdx = 101 ∧
    adrsCutFrame.mem = .entry :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem eval_be8_arg {args : List Val} {base : MemoryState} {k : Nat}
    {bits : BitVec 128}
    (hGet : Trusted.MirSemantics.getElem? args k = some (.scalar ⟨.isize, false, bits⟩))
    (hLt : bits.toNat < Nat.pow 2 64) :
    (SymValV2.intToBytes .big .i64 false (.intCast tyU64 (.arg k))).evalFrom args base =
      some (bytesVal (be 8 bits.toNat)) := by
  rw [SymValV2.evalFrom_intToBytes, SymValV2.evalFrom_intCast, SymValV2.evalFrom_arg, hGet]
  dsimp only [valIntCast?]
  rw [evalIntToIntCast_unsigned .isize .i64 false bits]
  dsimp only [valIntToBytes?, bytesVal, byteVal]
  have hMod : Nat.mod (Nat.mod bits.toNat (intWidthModulus .isize)) (intWidthModulus .i64) = bits.toNat := by
    have h1 : intWidthModulus .isize = Nat.pow 2 64 := rfl
    have h2 : intWidthModulus .i64 = Nat.pow 2 64 := rfl
    rw [h1, h2]
    change bits.toNat % Nat.pow 2 64 % Nat.pow 2 64 = bits.toNat
    rw [Nat.mod_eq_of_lt hLt, Nat.mod_eq_of_lt hLt]
  have h128 : bits.toNat < Nat.pow 2 128 := Nat.lt_trans hLt (by decide)
  have hWf : (ScalarVal.mk .i64 false (BitVec.ofNat 128 bits.toNat)).wf = true := by
    dsimp only [ScalarVal.wf]
    rw [truncateBits_of_toNat_lt (by rw [bv_toNat_ofNat_of_lt h128]; exact hLt)]
    exact beq_self_eq_true _
  rw [hMod, hWf]
  dsimp only [IntWidth.byteSize]
  rw [ite_bool_true (b := IntWidth.i64.beq IntWidth.i64 && false == false && true) rfl,
      bv_toNat_ofNat_of_lt h128, ← be8_eq]
  rfl

private theorem eval_be4_arg {args : List Val} {base : MemoryState} {k : Nat}
    {bits : BitVec 128}
    (hGet : Trusted.MirSemantics.getElem? args k = some (.scalar ⟨.isize, false, bits⟩))
    (hLt : bits.toNat < Nat.pow 2 64) :
    (SymValV2.intToBytes .big .i32 false (.intCast tyU32 (.arg k))).evalFrom args base =
      some (bytesVal (be 4 bits.toNat)) := by
  rw [SymValV2.evalFrom_intToBytes, SymValV2.evalFrom_intCast, SymValV2.evalFrom_arg, hGet]
  dsimp only [valIntCast?]
  rw [evalIntToIntCast_unsigned .isize .i32 false bits]
  dsimp only [valIntToBytes?, bytesVal, byteVal]
  have hMod : Nat.mod (Nat.mod bits.toNat (intWidthModulus .isize)) (intWidthModulus .i32) =
      bits.toNat % Nat.pow 2 32 := by
    have h1 : intWidthModulus .isize = Nat.pow 2 64 := rfl
    have h2 : intWidthModulus .i32 = Nat.pow 2 32 := rfl
    rw [h1, h2]
    change bits.toNat % Nat.pow 2 64 % Nat.pow 2 32 = bits.toNat % Nat.pow 2 32
    rw [Nat.mod_eq_of_lt hLt]
  have hLt32 : bits.toNat % Nat.pow 2 32 < Nat.pow 2 32 := Nat.mod_lt _ (by decide)
  have h128 : bits.toNat % Nat.pow 2 32 < Nat.pow 2 128 := Nat.lt_trans hLt32 (by decide)
  have hWf : (ScalarVal.mk .i32 false (BitVec.ofNat 128 (bits.toNat % Nat.pow 2 32))).wf = true := by
    dsimp only [ScalarVal.wf]
    rw [truncateBits_of_toNat_lt (by rw [bv_toNat_ofNat_of_lt h128]; exact hLt32)]
    exact beq_self_eq_true _
  rw [hMod, hWf]
  dsimp only [IntWidth.byteSize]
  rw [ite_bool_true (b := IntWidth.i32.beq IntWidth.i32 && false == false && true) rfl,
      bv_toNat_ofNat_of_lt h128, be4_mod_u32]
  rfl

private theorem eval_u8_cast_arg {args : List Val} {base : MemoryState} {k : Nat}
    {bits : BitVec 128}
    (hGet : Trusted.MirSemantics.getElem? args k = some (.scalar ⟨.isize, false, bits⟩))
    (hLt : bits.toNat < Nat.pow 2 64) :
    (SymValV2.intCast tyU8 (.arg k)).evalFrom args base =
      some (byteVal (UInt8.ofNat bits.toNat)) := by
  rw [SymValV2.evalFrom_intCast, SymValV2.evalFrom_arg, hGet]
  dsimp only [valIntCast?, byteVal]
  rw [evalIntToIntCast_unsigned .isize .i8 false bits]
  dsimp only
  have hMod : Nat.mod (Nat.mod bits.toNat (intWidthModulus .isize)) (intWidthModulus .i8) = bits.toNat % 256 := by
    have h1 : intWidthModulus .isize = Nat.pow 2 64 := rfl
    have h2 : intWidthModulus .i8 = 256 := rfl
    rw [h1, h2]
    change bits.toNat % Nat.pow 2 64 % 256 = bits.toNat % 256
    rw [Nat.mod_eq_of_lt hLt]
  rw [hMod]
  rfl

private theorem eval_projIndex_bytesVal {args : List Val} {base : MemoryState}
    {sv : SymValV2} {bs : List UInt8} {len idx : Nat} {b : UInt8}
    (hEv : sv.evalFrom args base = some (bytesVal bs))
    (hLen : bs.length = len)
    (hGet : Trusted.MirSemantics.getElem? bs idx = some b) :
    (SymValV2.projIndex len idx sv).evalFrom args base = some (byteVal b) := by
  rw [SymValV2.evalFrom_projIndex, hEv]
  dsimp only [valProjIndex?, bytesVal]
  rw [list_length_map, hLen, Nat.beq_refl]
  clear hEv hLen
  induction bs generalizing idx with
  | nil => cases hGet
  | cons x xr ih =>
    cases idx with
    | zero => cases hGet; rfl
    | succ i' => exact ih hGet

private theorem adrs_ret_eval {args : List Val} {base : MemoryState}
    {lBits tBits typBits kBits w2Bits w3Bits : BitVec 128}
    (hArgs : args = [.scalar ⟨.isize, false, lBits⟩, .scalar ⟨.isize, false, tBits⟩,
                     .scalar ⟨.i8, false, typBits⟩, .scalar ⟨.isize, false, kBits⟩,
                     .scalar ⟨.isize, false, w2Bits⟩, .scalar ⟨.isize, false, w3Bits⟩])
    (hL : lBits.toNat < Nat.pow 2 64) (hT : tBits.toNat < Nat.pow 2 64)
    (hTyp : typBits.toNat < 256) (hK : kBits.toNat < Nat.pow 2 64)
    (hW2 : w2Bits.toNat < Nat.pow 2 64) (hW3 : w3Bits.toNat < Nat.pow 2 64) :
    (SymValV2.array adrsRetElems).evalFrom args base =
      some (bytesVal (specAdrs lBits.toNat tBits.toNat typBits.toNat
        kBits.toNat w2Bits.toNat w3Bits.toNat)) := by
  have hG0 : Trusted.MirSemantics.getElem? args 0 = some (.scalar ⟨.isize, false, lBits⟩) := by rw [hArgs]; rfl
  have hG1 : Trusted.MirSemantics.getElem? args 1 = some (.scalar ⟨.isize, false, tBits⟩) := by rw [hArgs]; rfl
  have hG2 : Trusted.MirSemantics.getElem? args 2 = some (.scalar ⟨.i8, false, typBits⟩) := by rw [hArgs]; rfl
  have hG3 : Trusted.MirSemantics.getElem? args 3 = some (.scalar ⟨.isize, false, kBits⟩) := by rw [hArgs]; rfl
  have hG4 : Trusted.MirSemantics.getElem? args 4 = some (.scalar ⟨.isize, false, w2Bits⟩) := by rw [hArgs]; rfl
  have hG5 : Trusted.MirSemantics.getElem? args 5 = some (.scalar ⟨.isize, false, w3Bits⟩) := by rw [hArgs]; rfl
  have hEvL := eval_u8_cast_arg (base := base) hG0 hL
  have hEvT := eval_be8_arg (base := base) hG1 hT
  have hEvK := eval_be4_arg (base := base) hG3 hK
  have hEvW2 := eval_be4_arg (base := base) hG4 hW2
  have hEvW3 := eval_be4_arg (base := base) hG5 hW3
  have hEvTyp : (SymValV2.arg 2).evalFrom args base = some (byteVal (UInt8.ofNat typBits.toNat)) := by
    rw [SymValV2.evalFrom_arg, hG2]
    dsimp only [byteVal]
    apply congrArg some; apply congrArg Val.scalar; apply congrArg (ScalarVal.mk .i8 false)
    apply bitVec_eq_of_toNat_eq
    have h128 : typBits.toNat < Nat.pow 2 128 := Nat.lt_trans hTyp (by decide)
    rw [uint8_ofNat_toNat, Nat.mod_eq_of_lt hTyp, bv_toNat_ofNat_of_lt h128]
  have hCons := evalSymValsV2From_cons args base
  have hBe8 : ∀ n : Nat,
      be 8 n = [UInt8.ofNat (n / Nat.pow 256 7), UInt8.ofNat (n / Nat.pow 256 6),
                UInt8.ofNat (n / Nat.pow 256 5), UInt8.ofNat (n / Nat.pow 256 4),
                UInt8.ofNat (n / Nat.pow 256 3), UInt8.ofNat (n / Nat.pow 256 2),
                UInt8.ofNat (n / Nat.pow 256 1), UInt8.ofNat (n / Nat.pow 256 0)] := fun _ => rfl
  have hBe4 : ∀ n : Nat,
      be 4 n = [UInt8.ofNat (n / Nat.pow 256 3), UInt8.ofNat (n / Nat.pow 256 2),
                UInt8.ofNat (n / Nat.pow 256 1), UInt8.ofNat (n / Nat.pow 256 0)] := fun _ => rfl
  have hBe1 : ∀ n : Nat, be 1 n = [UInt8.ofNat (n / Nat.pow 256 0)] := fun _ => rfl
  rw [SymValV2.evalFrom_array]
  dsimp only [specAdrs, bytesVal]
  rw [hBe1 lBits.toNat, hBe8 tBits.toNat, hBe1 typBits.toNat,
      hBe4 kBits.toNat, hBe4 w2Bits.toNat, hBe4 w3Bits.toNat]
  have hDiv0 : ∀ n : Nat, n / Nat.pow 256 0 = n := fun n => Nat.div_one n
  rw [hDiv0 lBits.toNat, hDiv0 typBits.toNat]
  have hList : evalSymValsV2From args base adrsRetElems =
      some ([
        byteVal (UInt8.ofNat lBits.toNat),
        byteVal (UInt8.ofNat (tBits.toNat / Nat.pow 256 7)),
        byteVal (UInt8.ofNat (tBits.toNat / Nat.pow 256 6)),
        byteVal (UInt8.ofNat (tBits.toNat / Nat.pow 256 5)),
        byteVal (UInt8.ofNat (tBits.toNat / Nat.pow 256 4)),
        byteVal (UInt8.ofNat (tBits.toNat / Nat.pow 256 3)),
        byteVal (UInt8.ofNat (tBits.toNat / Nat.pow 256 2)),
        byteVal (UInt8.ofNat (tBits.toNat / Nat.pow 256 1)),
        byteVal (UInt8.ofNat (tBits.toNat / Nat.pow 256 0)),
        byteVal (UInt8.ofNat typBits.toNat),
        byteVal (UInt8.ofNat (kBits.toNat / Nat.pow 256 3)),
        byteVal (UInt8.ofNat (kBits.toNat / Nat.pow 256 2)),
        byteVal (UInt8.ofNat (kBits.toNat / Nat.pow 256 1)),
        byteVal (UInt8.ofNat (kBits.toNat / Nat.pow 256 0)),
        byteVal (UInt8.ofNat (w2Bits.toNat / Nat.pow 256 3)),
        byteVal (UInt8.ofNat (w2Bits.toNat / Nat.pow 256 2)),
        byteVal (UInt8.ofNat (w2Bits.toNat / Nat.pow 256 1)),
        byteVal (UInt8.ofNat (w2Bits.toNat / Nat.pow 256 0)),
        byteVal (UInt8.ofNat (w3Bits.toNat / Nat.pow 256 3)),
        byteVal (UInt8.ofNat (w3Bits.toNat / Nat.pow 256 2)),
        byteVal (UInt8.ofNat (w3Bits.toNat / Nat.pow 256 1)),
        byteVal (UInt8.ofNat (w3Bits.toNat / Nat.pow 256 0))
      ]) := by
    refine hCons _ _ _ _ hEvL (hCons _ _ _ _ (eval_projIndex_bytesVal hEvT rfl rfl)
      (hCons _ _ _ _ (eval_projIndex_bytesVal hEvT rfl rfl)
      (hCons _ _ _ _ (eval_projIndex_bytesVal hEvT rfl rfl)
      (hCons _ _ _ _ (eval_projIndex_bytesVal hEvT rfl rfl)
      (hCons _ _ _ _ (eval_projIndex_bytesVal hEvT rfl rfl)
      (hCons _ _ _ _ (eval_projIndex_bytesVal hEvT rfl rfl)
      (hCons _ _ _ _ (eval_projIndex_bytesVal hEvT rfl rfl)
      (hCons _ _ _ _ (eval_projIndex_bytesVal hEvT rfl rfl)
      (hCons _ _ _ _ hEvTyp
      (hCons _ _ _ _ (eval_projIndex_bytesVal hEvK rfl rfl)
      (hCons _ _ _ _ (eval_projIndex_bytesVal hEvK rfl rfl)
      (hCons _ _ _ _ (eval_projIndex_bytesVal hEvK rfl rfl)
      (hCons _ _ _ _ (eval_projIndex_bytesVal hEvK rfl rfl)
      (hCons _ _ _ _ (eval_projIndex_bytesVal hEvW2 rfl rfl)
      (hCons _ _ _ _ (eval_projIndex_bytesVal hEvW2 rfl rfl)
      (hCons _ _ _ _ (eval_projIndex_bytesVal hEvW2 rfl rfl)
      (hCons _ _ _ _ (eval_projIndex_bytesVal hEvW2 rfl rfl)
      (hCons _ _ _ _ (eval_projIndex_bytesVal hEvW3 rfl rfl)
      (hCons _ _ _ _ (eval_projIndex_bytesVal hEvW3 rfl rfl)
      (hCons _ _ _ _ (eval_projIndex_bytesVal hEvW3 rfl rfl)
      (hCons _ _ _ _ (eval_projIndex_bytesVal hEvW3 rfl rfl) rfl)))))))))))))))))))))
  rw [hList]; rfl

private theorem adrs_cut_concretize {args : List Val} {base : MemoryState}
    {lBits tBits typBits kBits w2Bits w3Bits : BitVec 128}
    (hArgs : args = [.scalar ⟨.isize, false, lBits⟩, .scalar ⟨.isize, false, tBits⟩,
                     .scalar ⟨.i8, false, typBits⟩, .scalar ⟨.isize, false, kBits⟩,
                     .scalar ⟨.isize, false, w2Bits⟩, .scalar ⟨.isize, false, w3Bits⟩])
    (hL : lBits.toNat < Nat.pow 2 64) (hT : tBits.toNat < Nat.pow 2 64)
    (hTyp : typBits.toNat < 256) (hK : kBits.toNat < Nat.pow 2 64)
    (hW2 : w2Bits.toNat < Nat.pow 2 64) (hW3 : w3Bits.toNat < Nat.pow 2 64) :
    ∃ ls, concretizeLocalsV2From args base adrsCutFrame.locals = some ls ∧
      Trusted.MirSemantics.getElem? ls 0 =
        some (.immediate (some (bytesVal (specAdrs lBits.toNat tBits.toNat typBits.toNat
          kBits.toNat w2Bits.toNat w3Bits.toNat)))) ∧
      deallocateFrameLocalsV2 base ls = .ok base := by
  have hRet := adrs_ret_eval (base := base) hArgs hL hT hTyp hK hW2 hW3
  have hToList : BinChunkTree.toList adrsCutFrame.locals =
      .val (.array adrsRetElems) ::
      .val (.arg 0) :: .val (.arg 1) :: .val (.arg 2) ::
      .val (.arg 3) :: .val (.arg 4) :: .val (.arg 5) ::
      List.replicate 55 .dead := by
    set_option maxRecDepth 2048 in rfl
  let expected := bytesVal (specAdrs lBits.toNat tBits.toNat typBits.toNat
    kBits.toNat w2Bits.toNat w3Bits.toNat)
  have hSl0 : (SymSlotV2.val (.array adrsRetElems)).concretizeFrom args base = some (.immediate (some expected)) := by
    dsimp only [SymSlotV2.concretizeFrom]; rw [hRet]
  have hSlA : ∀ k v, Trusted.MirSemantics.getElem? args k = some v →
      (SymSlotV2.val (.arg k)).concretizeFrom args base = some (.immediate (some v)) := by
    intro k v hg; dsimp only [SymSlotV2.concretizeFrom]; rw [SymValV2.evalFrom_arg, hg]
  have hG0 : Trusted.MirSemantics.getElem? args 0 = some (.scalar ⟨.isize, false, lBits⟩) := by rw [hArgs]; rfl
  have hG1 : Trusted.MirSemantics.getElem? args 1 = some (.scalar ⟨.isize, false, tBits⟩) := by rw [hArgs]; rfl
  have hG2 : Trusted.MirSemantics.getElem? args 2 = some (.scalar ⟨.i8, false, typBits⟩) := by rw [hArgs]; rfl
  have hG3 : Trusted.MirSemantics.getElem? args 3 = some (.scalar ⟨.isize, false, kBits⟩) := by rw [hArgs]; rfl
  have hG4 : Trusted.MirSemantics.getElem? args 4 = some (.scalar ⟨.isize, false, w2Bits⟩) := by rw [hArgs]; rfl
  have hG5 : Trusted.MirSemantics.getElem? args 5 = some (.scalar ⟨.isize, false, w3Bits⟩) := by rw [hArgs]; rfl
  have hConc : concretizeLocalsV2From args base adrsCutFrame.locals =
      some (.immediate (some expected) ::
            .immediate (some (.scalar ⟨.isize, false, lBits⟩)) ::
            .immediate (some (.scalar ⟨.isize, false, tBits⟩)) ::
            .immediate (some (.scalar ⟨.i8, false, typBits⟩)) ::
            .immediate (some (.scalar ⟨.isize, false, kBits⟩)) ::
            .immediate (some (.scalar ⟨.isize, false, w2Bits⟩)) ::
            .immediate (some (.scalar ⟨.isize, false, w3Bits⟩)) ::
            List.replicate 55 .dead) := by
    unfold concretizeLocalsV2From
    rw [binTreeToListMapOpt_eq_listMapOpt, hToList]
    exact listMapOpt_symSlot_cons _ _ _ _ hSl0
      (listMapOpt_symSlot_cons _ _ _ _ (hSlA 0 _ hG0)
      (listMapOpt_symSlot_cons _ _ _ _ (hSlA 1 _ hG1)
      (listMapOpt_symSlot_cons _ _ _ _ (hSlA 2 _ hG2)
      (listMapOpt_symSlot_cons _ _ _ _ (hSlA 3 _ hG3)
      (listMapOpt_symSlot_cons _ _ _ _ (hSlA 4 _ hG4)
      (listMapOpt_symSlot_cons _ _ _ _ (hSlA 5 _ hG5)
        (listMapOpt_symSlot_replicate_dead args base 55)))))))
  exact ⟨_, hConc, rfl, deallocateFrameLocalsV2_of_concretize hConc⟩

private theorem adrs_checkArgs {lBits tBits typBits kBits w2Bits w3Bits : BitVec 128}
    (hL : lBits.toNat < Nat.pow 2 64) (hT : tBits.toNat < Nat.pow 2 64)
    (hTyp : typBits.toNat < 256) (hK : kBits.toNat < Nat.pow 2 64)
    (hW2 : w2Bits.toNat < Nat.pow 2 64) (hW3 : w3Bits.toNat < Nat.pow 2 64) :
    checkArgsMatchV2
      [.scalar ⟨.isize, false, lBits⟩, .scalar ⟨.isize, false, tBits⟩,
       .scalar ⟨.i8, false, typBits⟩, .scalar ⟨.isize, false, kBits⟩,
       .scalar ⟨.isize, false, w2Bits⟩, .scalar ⟨.isize, false, w3Bits⟩]
      adrsArgTys = true := by
  dsimp only [adrsArgTys, checkArgsMatchV2]
  have h0 := checkValV2_unsigned_of_lt (w := .isize) hL
  have h1 := checkValV2_unsigned_of_lt (w := .isize) hT
  have h2 := checkValV2_unsigned_of_lt (w := .i8) hTyp
  have h3 := checkValV2_unsigned_of_lt (w := .isize) hK
  have h4 := checkValV2_unsigned_of_lt (w := .isize) hW2
  have h5 := checkValV2_unsigned_of_lt (w := .isize) hW3
  have hEqBv : ∀ bv : BitVec 128, bv = BitVec.ofNat 128 bv.toNat := fun bv =>
    bitVec_eq_of_toNat_eq (bv_toNat_ofNat_of_lt bv.isLt).symm
  rw [hEqBv lBits, hEqBv tBits, hEqBv typBits, hEqBv kBits, hEqBv w2Bits, hEqBv w3Bits]
  rw [h0, h1, h2, h3, h4, h5]; rfl

set_option maxRecDepth 2048 in
private theorem adrs_wp_at_ret {p : Program} {cm : CallerMemory} {base : MemoryState}
    {lBits tBits typBits kBits w2Bits w3Bits : BitVec 128}
    (hBody : Trusted.MirSemantics.getElem? p.bodies 0 = some Captured.body_0)
    (hCM : validCallerMemory cm = true)
    (hBaseScope : memInCallerScope cm base)
    (hL : lBits.toNat < Nat.pow 2 64) (hT : tBits.toNat < Nat.pow 2 64)
    (hTyp : typBits.toNat < 256) (hK : kBits.toNat < Nat.pow 2 64)
    (hW2 : w2Bits.toNat < Nat.pow 2 64) (hW3 : w3Bits.toNat < Nat.pow 2 64) :
    let args : List Val :=
      [.scalar ⟨.isize, false, lBits⟩, .scalar ⟨.isize, false, tBits⟩,
       .scalar ⟨.i8, false, typBits⟩, .scalar ⟨.isize, false, kBits⟩,
       .scalar ⟨.isize, false, w2Bits⟩, .scalar ⟨.isize, false, w3Bits⟩]
    let expected := bytesVal (specAdrs lBits.toNat tBits.toNat typBits.toNat
      kBits.toNat w2Bits.toNat w3Bits.toNat)
    ∃ fuel, wpReachV2 p
      (fun s => ∃ ls, s = stateV2 (frameV2 0 4 101 ls) cm base ∧
        Trusted.MirSemantics.getElem? ls 0 = some (.immediate (some expected)) ∧
        deallocateFrameLocalsV2 base ls = .ok base)
      fuel
      (stateV2 (frameV2 0 0 0 (initLocalsLoop Captured.body_0 args 0 Captured.body_0.locals)) cm base) := by
  intro args expected
  have hMatch := adrs_checkArgs hL hT hTyp hK hW2 hW3
  have hArgLen : ∀ k, k < Captured.body_0.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? args k = some v := by
    intro k hk
    cases k with | zero => exact ⟨_, rfl⟩ | succ k1 =>
    cases k1 with | zero => exact ⟨_, rfl⟩ | succ k2 =>
    cases k2 with | zero => exact ⟨_, rfl⟩ | succ k3 =>
    cases k3 with | zero => exact ⟨_, rfl⟩ | succ k4 =>
    cases k4 with | zero => exact ⟨_, rfl⟩ | succ k5 =>
    cases k5 with | zero => exact ⟨_, rfl⟩ | succ k6 =>
    exact False.elim (Nat.not_lt_zero k6 (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
      (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
      (Nat.lt_of_succ_lt_succ hk)))))))
  let stopP : State → Prop := fun s =>
    ∃ ls, s = stateV2 (frameV2 0 4 101 ls) cm base ∧
      Trusted.MirSemantics.getElem? ls 0 = some (.immediate (some expected)) ∧
      deallocateFrameLocalsV2 base ls = .ok base
  let onCB : BasicBlockId → FrameState → MemoryState → Prop := fun _ fr ms =>
    stopP (stateV2 fr cm ms)
  have hConc0 := initSymFrameV2_concretizeFrom (defId := 0) (body := Captured.body_0) (base := base) hArgLen
  refine symExecTreeV2WithTrees_wpUntilOkV2 (p := p) (body := Captured.body_0)
    (q := ⟨args, cm⟩) (base := base) (cuts := adrsRetCuts) (stop := stopP)
    (post := fun _ => False) (onCutBlock := onCB) (onCutCall := fun _ _ _ _ _ _ => False)
    hCM hBaseScope
    (fun _ fr ms h => ⟨0, wpUntilV2_stop h⟩)
    (fun _ _ _ _ _ _ h => False.elim h)
    hBody rfl (initSymFrameV2_locals_wf 0 Captured.body_0) hConc0 adrs_cut_tree ?_
  let ⟨lsEnd, hConcEnd, hLs0, hDealloc⟩ := adrs_cut_concretize (base := base) rfl hL hT hTyp hK hW2 hW3
  let ⟨hDef, hBlk, hSt, hMem⟩ := adrs_cut_meta
  refine ⟨symObsCheckValOnly_sound hMatch adrs_cut_obs_ok,
          base, frameV2 0 4 101 lsEnd, ?_, ?_, lsEnd, rfl, hLs0, hDealloc⟩
  · rw [hMem]; rfl
  · dsimp only [SymFrameV2.concretizeFrom]; rw [hConcEnd, hDef, hBlk, hSt]

private theorem adrs_verified (q : Query) (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    ∃ (layer tree typ keypair word2 word3 : ScalarVal),
      q.args = [.scalar layer, .scalar tree, .scalar typ,
                .scalar keypair, .scalar word2, .scalar word3] ∧
      WellFormedV2 (entryProgForBody Captured.program 0) q ∧
      returnsExact Captured.program 0 q
        ⟨bytesVal (specAdrs layer.bits.toNat tree.bits.toNat typ.bits.toNat
            keypair.bits.toNat word2.bits.toNat word3.bits.toNat),
         q.callerMem⟩ := by
  have hArgTys : (Captured.body_0.locals.drop 1).take Captured.body_0.argumentCount = adrsArgTys := rfl
  have hMatch : checkArgsMatchV2 q.args adrsArgTys = true := by rw [← hArgTys]; exact hValid.2.1
  rcases q with ⟨args, cm⟩
  cases args with | nil => cases hMatch | cons a0 r1 =>
  have hP0 := (Bool.and_eq_true _ _).mp hMatch
  cases r1 with | nil => cases hP0.2 | cons a1 r2 =>
  have hP1 := (Bool.and_eq_true _ _).mp hP0.2
  cases r2 with | nil => cases hP1.2 | cons a2 r3 =>
  have hP2 := (Bool.and_eq_true _ _).mp hP1.2
  cases r3 with | nil => cases hP2.2 | cons a3 r4 =>
  have hP3 := (Bool.and_eq_true _ _).mp hP2.2
  cases r4 with | nil => cases hP3.2 | cons a4 r5 =>
  have hP4 := (Bool.and_eq_true _ _).mp hP3.2
  cases r5 with | nil => cases hP4.2 | cons a5 r6 =>
  have hP5 := (Bool.and_eq_true _ _).mp hP4.2
  cases r6 with | cons _ _ => cases hP5.2 | nil =>
  let ⟨lBits, hE0, hL, _⟩ := checkValV2_uint_inv hP0.1
  let ⟨tBits, hE1, hT, _⟩ := checkValV2_uint_inv hP1.1
  let ⟨typBits, hE2, hTyp, _⟩ := checkValV2_uint_inv hP2.1
  let ⟨kBits, hE3, hK, _⟩ := checkValV2_uint_inv hP3.1
  let ⟨w2Bits, hE4, hW2, _⟩ := checkValV2_uint_inv hP4.1
  let ⟨w3Bits, hE5, hW3, _⟩ := checkValV2_uint_inv hP5.1
  subst hE0; subst hE1; subst hE2; subst hE3; subst hE4; subst hE5
  refine ⟨⟨.isize, false, lBits⟩, ⟨.isize, false, tBits⟩, ⟨.i8, false, typBits⟩,
          ⟨.isize, false, kBits⟩, ⟨.isize, false, w2Bits⟩, ⟨.isize, false, w3Bits⟩, rfl, ?_⟩
  let expected := bytesVal (specAdrs lBits.toNat tBits.toNat typBits.toNat
    kBits.toNat w2Bits.toNat w3Bits.toNat)
  have hSpecLen : (specAdrs lBits.toNat tBits.toNat typBits.toNat
      kBits.toNat w2Bits.toNat w3Bits.toNat).length = 22 := rfl
  let args0 : List Val :=
    [.scalar ⟨.isize, false, lBits⟩, .scalar ⟨.isize, false, tBits⟩,
     .scalar ⟨.i8, false, typBits⟩, .scalar ⟨.isize, false, kBits⟩,
     .scalar ⟨.isize, false, w2Bits⟩, .scalar ⟨.isize, false, w3Bits⟩]
  let ctx : BodyCtx := ⟨Captured.program, 0, Captured.body_0⟩
  have hInit := ctx.initStateV2_ok_frameV2 rfl rfl hValid rfl
  let ⟨_, hWp⟩ := adrs_wp_at_ret (p := entryProgForBody Captured.program 0)
    rfl hValid.1 (memInCallerScope_entry cm) hL hT hTyp hK hW2 hW3
  have hRuns : RunsV2 (entryProgForBody Captured.program 0)
      (fun o => o = .returned ⟨expected, cm⟩)
      (stateV2 (frameV2 0 0 0 (initLocalsLoop Captured.body_0 args0 0 Captured.body_0.locals))
        cm (entryMemoryWithCaller cm)) := by
    refine wpUntilV2_to_runsV2 ⟨_, wpUntilV2_mono (fun _ h => h) (fun _ h => False.elim h) (fun _ h => h) hWp⟩ ?_
    intro s ⟨ls, hS, hLs0, _⟩
    rw [hS]
    have hR := refsValidInMem_bytesVal (entryMemoryWithCaller cm)
      (specAdrs lBits.toNat tBits.toNat typBits.toNat kBits.toNat w2Bits.toNat w3Bits.toNat)
    rw [hSpecLen] at hR
    have hSp := valueAccessSpans_bytesVal (entryMemoryWithCaller cm)
      (specAdrs lBits.toNat tBits.toNat typBits.toNat kBits.toNat w2Bits.toNat w3Bits.toNat)
    rw [hSpecLen] at hSp
    exact runsV2_done (evalStepV2_return_entry_any hValid.1 rfl rfl rfl rfl rfl rfl rfl hLs0 hR (by rw [hSp]; rfl)) rfl
  let ⟨_, hExec⟩ := execProgV2_of_runsV2 hInit hRuns
  let ⟨hWfRes, hBeh, hNdiv, hPost⟩ := spec_and_behaviorV2_of_exec_eq hExec
  exact ⟨hWfRes, hNdiv, hBeh, hPost (fun o => o = .returned ⟨expected, cm⟩) rfl⟩

private theorem adrs_callee_returns {p : Program} {dst : Place} {t : BasicBlockId}
    {stack : List FrameState} {cm : CallerMemory} {base : MemoryState}
    {lBits tBits typBits kBits w2Bits w3Bits : BitVec 128}
    (hBody : Trusted.MirSemantics.getElem? p.bodies 0 = some Captured.body_0)
    (hCM : validCallerMemory cm = true)
    (hBaseScope : memInCallerScope cm base)
    (hL : lBits.toNat < Nat.pow 2 64) (hT : tBits.toNat < Nat.pow 2 64)
    (hTyp : typBits.toNat < 256) (hK : kBits.toNat < Nat.pow 2 64)
    (hW2 : w2Bits.toNat < Nat.pow 2 64) (hW3 : w3Bits.toNat < Nat.pow 2 64) :
    let args : List Val :=
      [.scalar ⟨.isize, false, lBits⟩, .scalar ⟨.isize, false, tBits⟩,
       .scalar ⟨.i8, false, typBits⟩, .scalar ⟨.isize, false, kBits⟩,
       .scalar ⟨.isize, false, w2Bits⟩, .scalar ⟨.isize, false, w3Bits⟩]
    let expected := bytesVal (specAdrs lBits.toNat tBits.toNat typBits.toNat
      kBits.toNat w2Bits.toNat w3Bits.toNat)
    ∃ fuel, wpUntilV2 p
      (CalleeReturnsV2 p 0 dst t stack cm (fun r memD => r = expected ∧ memD = base))
      (fun _ => False) (fun _ => False) fuel
      (mkStateV2 (calleeFrameV2 0
        (initLocalsLoop Captured.body_0 args 0 Captured.body_0.locals) dst t :: stack) cm base) := by
  intro args expected
  have hClean : bodyIsCleanLeafV2 Captured.body_0 = true := rfl
  let ⟨fuel, hWp⟩ := adrs_wp_at_ret hBody hCM hBaseScope hL hT hTyp hK hW2 hW3
  have hLift := wpReachV2_lift_callee (dst := dst) (t := t) (stack := stack) hBody hClean rfl rfl hWp
  have hSpecLen : (specAdrs lBits.toNat tBits.toNat typBits.toNat
      kBits.toNat w2Bits.toNat w3Bits.toNat).length = 22 := rfl
  refine ⟨fuel, wpUntilV2_mono ?_ (fun _ h => h) (fun _ h => h) hLift⟩
  intro s ⟨frEnd, mEnd, hS, _, _, ls, hFr, hLs0, hDealloc⟩
  cases hFr
  rw [hS]
  have hR := refsValidInMem_bytesVal base
    (specAdrs lBits.toNat tBits.toNat typBits.toNat kBits.toNat w2Bits.toNat w3Bits.toNat)
  rw [hSpecLen] at hR
  have hSp := valueAccessSpans_bytesVal base
    (specAdrs lBits.toNat tBits.toNat typBits.toNat kBits.toNat w2Bits.toNat w3Bits.toNat)
  rw [hSpecLen] at hSp
  refine ⟨setRetMeta (some dst) (some t) (frameV2 0 4 101 ls), Captured.body_0,
    _, .array tyU8 22, expected, base,
    rfl, rfl, rfl, rfl, ?_, hBody, rfl, rfl, rfl, rfl, rfl, rfl, hLs0, hDealloc, ?_, ?_, rfl, rfl⟩
  · unfold activeFrameBody; exact hBody
  · exact hR
  · change spansPairwiseDisjoint (valueAccessSpans base (.array tyU8 22) expected) = true
    rw [hSp]; rfl

/-! ## Body 1: `hash::Position::<'_>::adrs` -/

private abbrev posAdrsArgTys : List MirTy :=
  [Captured.ty_0, tyU8, tyUsize, tyUsize]

private abbrev posAdrsCallCuts : SymCutConfigV2 := ⟨[], [], [(0, 12)]⟩

private noncomputable def posAdrsCutFrame : SymFrameV2 :=
  match symExecTreeV2 Captured.body_1 posAdrsCallCuts 32 (initSymFrameV2 1 Captured.body_1) [] with
  | .ok (.cutBlock 0 fr _) => fr
  | _ => initSymFrameV2 1 Captured.body_1

private noncomputable def posAdrsCutObs : List SymObligationV2 :=
  match symExecTreeV2 Captured.body_1 posAdrsCallCuts 32 (initSymFrameV2 1 Captured.body_1) [] with
  | .ok (.cutBlock 0 _ obs) => obs
  | _ => []

private theorem posAdrs_cut_tree :
    symExecTreeV2 Captured.body_1 posAdrsCallCuts 32 (initSymFrameV2 1 Captured.body_1) [] =
      .ok (.cutBlock 0 posAdrsCutFrame posAdrsCutObs) := rfl

private theorem posAdrs_cut_obs_ok :
    symObsCheckValOnly posAdrsArgTys posAdrsCutObs = true := rfl

private theorem posAdrs_cut_meta :
    posAdrsCutFrame.defId = 1 ∧
    posAdrsCutFrame.blockIdx = 0 ∧
    posAdrsCutFrame.stmtIdx = 12 ∧
    posAdrsCutFrame.mem = .entry :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem posAdrs_cut_toList :
    BinChunkTree.toList posAdrsCutFrame.locals =
      [ .uninit (.array tyU8 22),
        .val (.arg 0), .val (.arg 1), .val (.arg 2), .val (.arg 3),
        .val (.projField 1 (.arg 0)),
        .val (.projField 2 (.arg 0)),
        .val (.arg 1),
        .val (.projField 3 (.arg 0)),
        .val (.arg 2),
        .val (.arg 3) ] := rfl

private theorem positionAdrs_verified (q : Query) (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    ∃ (pRef : PtrVal) (layer tree leaf typ word2 word3 : ScalarVal),
      q.args = [.tuple [.ptr pRef, .scalar layer, .scalar tree, .scalar leaf],
                .scalar typ, .scalar word2, .scalar word3] ∧
      WellFormedV2 (entryProgForBody Captured.program 1) q ∧
      returnsExact Captured.program 1 q
        ⟨bytesVal (specAdrs layer.bits.toNat tree.bits.toNat typ.bits.toNat
            leaf.bits.toNat word2.bits.toNat word3.bits.toNat),
         q.callerMem⟩ := by
  have hArgTys : (Captured.body_1.locals.drop 1).take Captured.body_1.argumentCount = posAdrsArgTys := rfl
  have hMatch : checkArgsMatchV2 q.args posAdrsArgTys = true := by rw [← hArgTys]; exact hValid.2.1
  rcases q with ⟨args, cm⟩
  cases args with | nil => cases hMatch | cons a0 r1 =>
  have hP0 := (Bool.and_eq_true _ _).mp hMatch
  cases r1 with | nil => cases hP0.2 | cons a1 r2 =>
  have hP1 := (Bool.and_eq_true _ _).mp hP0.2
  cases r2 with | nil => cases hP1.2 | cons a2 r3 =>
  have hP2 := (Bool.and_eq_true _ _).mp hP1.2
  cases r3 with | nil => cases hP2.2 | cons a3 r4 =>
  have hP3 := (Bool.and_eq_true _ _).mp hP2.2
  cases r4 with | cons _ _ => cases hP3.2 | nil =>
  let ⟨fs, hA0, hFs⟩ := checkValV2_struct_inv hP0.1
  subst hA0
  rw [checkValV2List_eq_checkArgsMatchV2] at hFs
  cases fs with | nil => cases hFs | cons f0 fr1 =>
  have hF0 := (Bool.and_eq_true _ _).mp hFs
  cases fr1 with | nil => cases hF0.2 | cons f1 fr2 =>
  have hF1 := (Bool.and_eq_true _ _).mp hF0.2
  cases fr2 with | nil => cases hF1.2 | cons f2 fr3 =>
  have hF2 := (Bool.and_eq_true _ _).mp hF1.2
  cases fr3 with | nil => cases hF2.2 | cons f3 fr4 =>
  have hF3 := (Bool.and_eq_true _ _).mp hF2.2
  cases fr4 with | cons _ _ => cases hF3.2 | nil =>
  let ⟨pRef, hEqP, _⟩ := checkValV2_ref_array_inv hF0.1
  let ⟨lBits, hEqL, hL, _⟩ := checkValV2_uint_inv hF1.1
  let ⟨tBits, hEqT, hT, _⟩ := checkValV2_uint_inv hF2.1
  let ⟨lfBits, hEqLf, hLf, _⟩ := checkValV2_uint_inv hF3.1
  let ⟨typBits, hEqTyp, hTyp, _⟩ := checkValV2_uint_inv hP1.1
  let ⟨w2Bits, hEqW2, hW2, _⟩ := checkValV2_uint_inv hP2.1
  let ⟨w3Bits, hEqW3, hW3, _⟩ := checkValV2_uint_inv hP3.1
  subst hEqP; subst hEqL; subst hEqT; subst hEqLf; subst hEqTyp; subst hEqW2; subst hEqW3
  refine ⟨pRef, ⟨.isize, false, lBits⟩, ⟨.isize, false, tBits⟩, ⟨.isize, false, lfBits⟩,
          ⟨.i8, false, typBits⟩, ⟨.isize, false, w2Bits⟩, ⟨.isize, false, w3Bits⟩, rfl, ?_⟩
  let posVal : Val := .tuple [.ptr pRef, .scalar ⟨.isize, false, lBits⟩,
                              .scalar ⟨.isize, false, tBits⟩, .scalar ⟨.isize, false, lfBits⟩]
  let args0 : List Val := [posVal, .scalar ⟨.i8, false, typBits⟩,
                           .scalar ⟨.isize, false, w2Bits⟩, .scalar ⟨.isize, false, w3Bits⟩]
  let base := entryMemoryWithCaller cm
  let expected := bytesVal (specAdrs lBits.toNat tBits.toNat typBits.toNat
    lfBits.toNat w2Bits.toNat w3Bits.toNat)
  have hSpecLen : (specAdrs lBits.toNat tBits.toNat typBits.toNat
      lfBits.toNat w2Bits.toNat w3Bits.toNat).length = 22 := rfl
  let p1 := entryProgForBody Captured.program 1
  let ctx : BodyCtx := ⟨Captured.program, 1, Captured.body_1⟩
  have hInit := ctx.initStateV2_ok_frameV2 rfl rfl hValid rfl
  have hArgLen : ∀ k, k < Captured.body_1.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? args0 k = some v := by
    intro k hk
    cases k with | zero => exact ⟨_, rfl⟩ | succ k1 =>
    cases k1 with | zero => exact ⟨_, rfl⟩ | succ k2 =>
    cases k2 with | zero => exact ⟨_, rfl⟩ | succ k3 =>
    cases k3 with | zero => exact ⟨_, rfl⟩ | succ k4 =>
    exact False.elim (Nat.not_lt_zero k4 (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
      (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))))
  let lsCall : List LocalSlot :=
    [ .immediate none,
      .immediate (some posVal),
      .immediate (some (.scalar ⟨.i8, false, typBits⟩)),
      .immediate (some (.scalar ⟨.isize, false, w2Bits⟩)),
      .immediate (some (.scalar ⟨.isize, false, w3Bits⟩)),
      .immediate (some (.scalar ⟨.isize, false, lBits⟩)),
      .immediate (some (.scalar ⟨.isize, false, tBits⟩)),
      .immediate (some (.scalar ⟨.i8, false, typBits⟩)),
      .immediate (some (.scalar ⟨.isize, false, lfBits⟩)),
      .immediate (some (.scalar ⟨.isize, false, w2Bits⟩)),
      .immediate (some (.scalar ⟨.isize, false, w3Bits⟩)) ]
  let lsAfterArgs : List LocalSlot :=
    [ .immediate none,
      .immediate (some posVal),
      .immediate (some (.scalar ⟨.i8, false, typBits⟩)),
      .immediate (some (.scalar ⟨.isize, false, w2Bits⟩)),
      .immediate (some (.scalar ⟨.isize, false, w3Bits⟩)),
      .immediate none, .immediate none, .immediate none,
      .immediate none, .immediate none, .immediate none ]
  let lsBb1 : List LocalSlot :=
    [ .immediate (some expected),
      .immediate (some posVal),
      .immediate (some (.scalar ⟨.i8, false, typBits⟩)),
      .immediate (some (.scalar ⟨.isize, false, w2Bits⟩)),
      .immediate (some (.scalar ⟨.isize, false, w3Bits⟩)),
      .immediate none, .immediate none, .immediate none,
      .immediate none, .immediate none, .immediate none ]
  have hConc0 := initSymFrameV2_concretizeFrom (defId := 1) (body := Captured.body_1) (base := base) hArgLen
  have hConcCall : concretizeLocalsV2From args0 base posAdrsCutFrame.locals = some lsCall := by
    unfold concretizeLocalsV2From
    rw [binTreeToListMapOpt_eq_listMapOpt, posAdrs_cut_toList]
    exact listMapOpt_symSlot_cons _ _ _ _ rfl
      (listMapOpt_symSlot_cons _ _ _ _ (by dsimp only [SymSlotV2.concretizeFrom]; rw [SymValV2.evalFrom_arg]; rfl)
      (listMapOpt_symSlot_cons _ _ _ _ (by dsimp only [SymSlotV2.concretizeFrom]; rw [SymValV2.evalFrom_arg]; rfl)
      (listMapOpt_symSlot_cons _ _ _ _ (by dsimp only [SymSlotV2.concretizeFrom]; rw [SymValV2.evalFrom_arg]; rfl)
      (listMapOpt_symSlot_cons _ _ _ _ (by dsimp only [SymSlotV2.concretizeFrom]; rw [SymValV2.evalFrom_arg]; rfl)
      (listMapOpt_symSlot_cons _ _ _ _ (by dsimp only [SymSlotV2.concretizeFrom]; rw [SymValV2.evalFrom_projField, SymValV2.evalFrom_arg]; rfl)
      (listMapOpt_symSlot_cons _ _ _ _ (by dsimp only [SymSlotV2.concretizeFrom]; rw [SymValV2.evalFrom_projField, SymValV2.evalFrom_arg]; rfl)
      (listMapOpt_symSlot_cons _ _ _ _ (by dsimp only [SymSlotV2.concretizeFrom]; rw [SymValV2.evalFrom_arg]; rfl)
      (listMapOpt_symSlot_cons _ _ _ _ (by dsimp only [SymSlotV2.concretizeFrom]; rw [SymValV2.evalFrom_projField, SymValV2.evalFrom_arg]; rfl)
      (listMapOpt_symSlot_cons _ _ _ _ (by dsimp only [SymSlotV2.concretizeFrom]; rw [SymValV2.evalFrom_arg]; rfl)
      (listMapOpt_symSlot_cons _ _ _ _ (by dsimp only [SymSlotV2.concretizeFrom]; rw [SymValV2.evalFrom_arg]; rfl) rfl))))))))))
  have hPost : ∃ fuel, wpUntilOkV2 p1 (fun _ => False) (fun o => o = .returned ⟨expected, cm⟩) fuel
      (stateV2 (frameV2 1 0 12 lsCall) cm base) := by
    have hCall : evalStepV2 p1 (mkStateV2 [frameV2 1 0 12 lsCall] cm base) =
        .step (mkStateV2
          [calleeFrameV2 0
            (initLocalsLoop Captured.body_0
              [.scalar ⟨.isize, false, lBits⟩, .scalar ⟨.isize, false, tBits⟩,
               .scalar ⟨.i8, false, typBits⟩, .scalar ⟨.isize, false, lfBits⟩,
               .scalar ⟨.isize, false, w2Bits⟩, .scalar ⟨.isize, false, w3Bits⟩]
              0 Captured.body_0.locals)
            ⟨0, []⟩ 1,
           frameV2 1 0 12 lsAfterArgs] cm base) :=
      evalStepV2_call_ok (p := p1) (caller := frameV2 1 0 12 lsCall) (rest := []) (cm := cm)
        (mem := base) (mem1 := base) (body := Captured.body_1) (calleeBody := Captured.body_0)
        (dstTy := .array tyU8 22) (retTy := .array tyU8 22)
        (typedArgs := [(tyUsize, .scalar ⟨.isize, false, lBits⟩), (tyUsize, .scalar ⟨.isize, false, tBits⟩),
                       (tyU8, .scalar ⟨.i8, false, typBits⟩), (tyUsize, .scalar ⟨.isize, false, lfBits⟩),
                       (tyUsize, .scalar ⟨.isize, false, w2Bits⟩), (tyUsize, .scalar ⟨.isize, false, w3Bits⟩)])
        (locals1 := lsAfterArgs) (dslot := .immediate none)
        rfl rfl rfl rfl rfl (fun _ h => by cases h) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun h => by cases h) rfl (adrs_checkArgs hL hT hTyp hLf hW2 hW3) rfl rfl
    have hSum := adrs_callee_returns (p := p1) (dst := ⟨0, []⟩) (t := 1)
      (stack := [frameV2 1 0 12 lsAfterArgs]) (cm := cm) (base := base)
      rfl hValid.1 (memInCallerScope_entry cm) hL hT hTyp hLf hW2 hW3
    refine wpUntilV2_call (p := p1) hCall rfl rfl rfl rfl rfl rfl
      (let ⟨f, hf⟩ := hSum; ⟨f, wpUntilV2_mono (fun _ h => h) (fun _ h => False.elim h) (fun _ h => h) hf⟩) ?_
    intro r memD ⟨hR, hM⟩
    subst hR; subst hM
    have hChkExp : checkValV2 expected (.array tyU8 22) = true := by
      have hC := checkValV2_bytesVal (specAdrs lBits.toNat tBits.toNat typBits.toNat
        lfBits.toNat w2Bits.toNat w3Bits.toNat)
      rw [hSpecLen] at hC; exact hC
    refine ⟨lsBb1, base, writePlaceV2_imm_ok hChkExp rfl rfl, 7, ?_⟩
    have hS0 : evalStepV2 p1 (stateV2 (frameV2 1 1 0 lsBb1) cm base) =
        .step (stateV2 (frameV2 1 1 1 (lsBb1.set 10 .dead)) cm base) := rfl
    have hS1 : evalStepV2 p1 (stateV2 (frameV2 1 1 1 (lsBb1.set 10 .dead)) cm base) =
        .step (stateV2 (frameV2 1 1 2 ((lsBb1.set 10 .dead).set 9 .dead)) cm base) := rfl
    have hS2 : evalStepV2 p1 (stateV2 (frameV2 1 1 2 ((lsBb1.set 10 .dead).set 9 .dead)) cm base) =
        .step (stateV2 (frameV2 1 1 3 (((lsBb1.set 10 .dead).set 9 .dead).set 8 .dead)) cm base) := rfl
    have hS3 : evalStepV2 p1 (stateV2 (frameV2 1 1 3 (((lsBb1.set 10 .dead).set 9 .dead).set 8 .dead)) cm base) =
        .step (stateV2 (frameV2 1 1 4 ((((lsBb1.set 10 .dead).set 9 .dead).set 8 .dead).set 7 .dead)) cm base) := rfl
    have hS4 : evalStepV2 p1 (stateV2 (frameV2 1 1 4 ((((lsBb1.set 10 .dead).set 9 .dead).set 8 .dead).set 7 .dead)) cm base) =
        .step (stateV2 (frameV2 1 1 5 (((((lsBb1.set 10 .dead).set 9 .dead).set 8 .dead).set 7 .dead).set 6 .dead)) cm base) := rfl
    have hS5 : evalStepV2 p1 (stateV2 (frameV2 1 1 5 (((((lsBb1.set 10 .dead).set 9 .dead).set 8 .dead).set 7 .dead).set 6 .dead)) cm base) =
        .step (stateV2 (frameV2 1 1 6 ((((((lsBb1.set 10 .dead).set 9 .dead).set 8 .dead).set 7 .dead).set 6 .dead).set 5 .dead)) cm base) := rfl
    have hRef := refsValidInMem_bytesVal base
      (specAdrs lBits.toNat tBits.toNat typBits.toNat lfBits.toNat w2Bits.toNat w3Bits.toNat)
    rw [hSpecLen] at hRef
    have hSp := valueAccessSpans_bytesVal base
      (specAdrs lBits.toNat tBits.toNat typBits.toNat lfBits.toNat w2Bits.toNat w3Bits.toNat)
    rw [hSpecLen] at hSp
    have hRet := evalStepV2_return_entry_any (p := p1) (body := Captured.body_1)
      (defId := 1) (b := 1) (i := 6)
      (l := (((((lsBb1.set 10 .dead).set 9 .dead).set 8 .dead).set 7 .dead).set 6 .dead).set 5 .dead)
      (retTy := .array tyU8 22) (retVal := expected)
      hValid.1 rfl rfl rfl rfl rfl rfl rfl rfl hRef (by rw [hSp]; rfl)
    exact wpUntilV2_step_eq hS0 (wpUntilV2_step_eq hS1 (wpUntilV2_step_eq hS2
      (wpUntilV2_step_eq hS3 (wpUntilV2_step_eq hS4 (wpUntilV2_step_eq hS5
        (wpUntilV2_done_eq hRet rfl))))))
  have hWp : ∃ fuel, wpUntilOkV2 p1 (fun _ => False) (fun o => o = .returned ⟨expected, cm⟩) fuel
      (stateV2 (frameV2 1 0 0 (initLocalsLoop Captured.body_1 args0 0 Captured.body_1.locals)) cm base) := by
    let onCB : BasicBlockId → FrameState → MemoryState → Prop := fun _ fr ms =>
      fr = frameV2 1 0 12 lsCall ∧ ms = base
    refine symExecTreeV2WithTrees_wpUntilOkV2 (p := p1) (body := Captured.body_1)
      (q := ⟨args0, cm⟩) (base := base) (cuts := posAdrsCallCuts) (stop := fun _ => False)
      (post := fun o => o = .returned ⟨expected, cm⟩) (onCutBlock := onCB)
      (onCutCall := fun _ _ _ _ _ _ => False)
      hValid.1 (memInCallerScope_entry cm)
      (fun _ _ _ ⟨hFr, hMs⟩ => by rw [hFr, hMs]; exact hPost)
      (fun _ _ _ _ _ _ h => False.elim h)
      rfl rfl (initSymFrameV2_locals_wf 1 Captured.body_1) hConc0 posAdrs_cut_tree ?_
    let ⟨hDef, hBlk, hSt, hMem⟩ := posAdrs_cut_meta
    refine ⟨symObsCheckValOnly_sound hMatch posAdrs_cut_obs_ok, base, frameV2 1 0 12 lsCall, ?_, ?_, rfl, rfl⟩
    · rw [hMem]; rfl
    · dsimp only [SymFrameV2.concretizeFrom]; rw [hConcCall, hDef, hBlk, hSt]
  have hRuns : RunsV2 p1 (fun o => o = .returned ⟨expected, cm⟩)
      (stateV2 (frameV2 1 0 0 (initLocalsLoop Captured.body_1 args0 0 Captured.body_1.locals)) cm base) :=
    wpUntilV2_to_runsV2 hWp (fun _ h => False.elim h)
  let ⟨_, hExec⟩ := execProgV2_of_runsV2 hInit hRuns
  let ⟨hWfRes, hBeh, hNdiv, hPostExec⟩ := spec_and_behaviorV2_of_exec_eq hExec
  exact ⟨hWfRes, hNdiv, hBeh, hPostExec (fun o => o = .returned ⟨expected, cm⟩) rfl⟩

/-! ## Body 2: `verify::position_coords` -/

private abbrev posArgTys : List MirTy := [tyUsize, tyUsize]

private abbrev posBranch0Sv : SymValV2 :=
  .structVal Captured.ty_1
    [ .binOp .shr (.arg 0) (.conc (.scalar ⟨.i32, true, BitVec.ofNat 128 5⟩)),
      .binOp .bitAnd (.arg 0) (.conc (.scalar ⟨.isize, false, BitVec.ofNat 128 31⟩)) ]

private abbrev posBranch1Sv : SymValV2 :=
  let e := SymValV2.binOp .shr (.arg 0) (.conc (.scalar ⟨.i32, true, BitVec.ofNat 128 5⟩))
  .structVal Captured.ty_1
    [ .binOp .shr e (.conc (.scalar ⟨.i32, true, BitVec.ofNat 128 5⟩)),
      .binOp .bitAnd e (.conc (.scalar ⟨.isize, false, BitVec.ofNat 128 31⟩)) ]

private abbrev posBranch2Sv : SymValV2 :=
  let e := SymValV2.binOp .shr (.arg 0) (.conc (.scalar ⟨.i32, true, BitVec.ofNat 128 10⟩))
  .structVal Captured.ty_1
    [ .binOp .shr e (.conc (.scalar ⟨.i32, true, BitVec.ofNat 128 18⟩)),
      .binOp .bitAnd e (.conc (.scalar ⟨.isize, false, BitVec.ofNat 128 262143⟩)) ]

private abbrev posBranchOtherSv : SymValV2 :=
  .structVal Captured.ty_1
    [ .binOp .shr (.arg 0) (.conc (.scalar ⟨.i32, true, BitVec.ofNat 128 28⟩)),
      .conc (.scalar ⟨.isize, false, BitVec.ofNat 128 0⟩) ]

private abbrev posRetCuts : SymCutConfigV2 := ⟨[5], [], []⟩

private noncomputable def posCutFrame (branchIdx : Nat) : SymFrameV2 :=
  match symExecTreeV2 Captured.body_2 posRetCuts 64 (initSymFrameV2 2 Captured.body_2) [] with
  | .ok (.splitInt _ _ _ _
      (.cons _ (.cutBlock 5 fr0 _)
      (.cons _ (.cutBlock 5 fr1 _)
      (.cons _ (.cutBlock 5 fr2 _)
      (.nil (.cutBlock 5 frOther _)))))) =>
    match branchIdx with
    | 1 => fr0
    | 2 => fr1
    | 3 => fr2
    | _ => frOther
  | _ => initSymFrameV2 2 Captured.body_2

private noncomputable def posCutObs (branchIdx : Nat) : List SymObligationV2 :=
  match symExecTreeV2 Captured.body_2 posRetCuts 64 (initSymFrameV2 2 Captured.body_2) [] with
  | .ok (.splitInt _ _ _ obsHead
      (.cons _ (.cutBlock 5 _ obs0)
      (.cons _ (.cutBlock 5 _ obs1)
      (.cons _ (.cutBlock 5 _ obs2)
      (.nil (.cutBlock 5 _ obsOther)))))) =>
    match branchIdx with
    | 0 => obsHead
    | 1 => obs0
    | 2 => obs1
    | 3 => obs2
    | _ => obsOther
  | _ => []

private theorem pos_cut_tree :
    symExecTreeV2 Captured.body_2 posRetCuts 64 (initSymFrameV2 2 Captured.body_2) [] =
      .ok (.splitInt .isize false (.arg 1) (posCutObs 0)
        (.cons (BitVec.ofNat 128 0) (.cutBlock 5 (posCutFrame 1) (posCutObs 1))
        (.cons (BitVec.ofNat 128 1) (.cutBlock 5 (posCutFrame 2) (posCutObs 2))
        (.cons (BitVec.ofNat 128 2) (.cutBlock 5 (posCutFrame 3) (posCutObs 3))
        (.nil (.cutBlock 5 (posCutFrame 4) (posCutObs 4))))))) := rfl

private theorem pos_cut_obs_ok :
    symObsCheckValOnly posArgTys (posCutObs 0) = true ∧
    symObsCheckValOnly posArgTys (posCutObs 1) = true ∧
    symObsCheckValOnly posArgTys (posCutObs 2) = true ∧
    symObsCheckValOnly posArgTys (posCutObs 3) = true ∧
    symObsCheckValOnly posArgTys (posCutObs 4) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem eval_usize_shr {args : List Val} {base : MemoryState}
    {sv : SymValV2} {n shift : Nat}
    (hEv : sv.evalFrom args base = some (usizeVal n))
    (hLt : n < Nat.pow 2 64) (hShift : shift < 64) :
    (SymValV2.binOp .shr sv (.conc (.scalar ⟨.i32, true, BitVec.ofNat 128 shift⟩))).evalFrom args base =
      some (usizeVal (n / Nat.pow 2 shift)) := by
  rw [SymValV2.evalFrom_binOp, hEv, SymValV2.evalFrom_conc]
  dsimp only [valBinOp?, usizeVal]
  have h128N : n < Nat.pow 2 128 := Nat.lt_trans hLt (by decide)
  have h128S : shift < Nat.pow 2 128 := Nat.lt_trans hShift (by decide)
  have hN : (BitVec.ofNat 128 n).toNat < intWidthModulus .isize := by
    rw [bv_toNat_ofNat_of_lt h128N]; exact hLt
  have hS : (BitVec.ofNat 128 shift).toNat < intWidthHalfModulus .i32 := by
    rw [bv_toNat_ofNat_of_lt h128S]; exact Nat.lt_trans hShift (by decide)
  rw [evalBinOp_shr_unsigned_signed_rhs_eq .isize .i32 hN hS]
  dsimp only
  rw [bv_toNat_ofNat_of_lt h128N, bv_toNat_ofNat_of_lt h128S]
  have hModS : Nat.mod shift IntWidth.isize.bitWidth = shift := Nat.mod_eq_of_lt hShift
  rw [hModS]
  have hShr : Nat.shiftRight n shift = n / Nat.pow 2 shift :=
    Nat.shiftRight_eq_div_pow n shift
  rw [hShr]

private theorem eval_usize_and_mask {args : List Val} {base : MemoryState}
    {sv : SymValV2} {n : Nat} (k : Nat)
    (hEv : sv.evalFrom args base = some (usizeVal n))
    (hLt : n < Nat.pow 2 64) (hPowLt : Nat.pow 2 k < Nat.pow 2 64) :
    (SymValV2.binOp .bitAnd sv (.conc (.scalar ⟨.isize, false, BitVec.ofNat 128 (Nat.pow 2 k - 1)⟩))).evalFrom args base =
      some (usizeVal (n % Nat.pow 2 k)) := by
  rw [SymValV2.evalFrom_binOp, hEv, SymValV2.evalFrom_conc]
  dsimp only [valBinOp?, usizeVal]
  have h128N : n < Nat.pow 2 128 := Nat.lt_trans hLt (by decide)
  have hMaskLt : Nat.pow 2 k - 1 < Nat.pow 2 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hPowLt
  have h128M : Nat.pow 2 k - 1 < Nat.pow 2 128 := Nat.lt_trans hMaskLt (by decide)
  have hN : (BitVec.ofNat 128 n).toNat < intWidthModulus .isize := by
    rw [bv_toNat_ofNat_of_lt h128N]; exact hLt
  have hM : (BitVec.ofNat 128 (Nat.pow 2 k - 1)).toNat < intWidthModulus .isize := by
    rw [bv_toNat_ofNat_of_lt h128M]; exact hMaskLt
  rw [evalBinOp_bitAnd_eq .isize false _ _ hN hM]
  dsimp only
  rw [bv_toNat_ofNat_of_lt h128N, bv_toNat_ofNat_of_lt h128M]
  have hLand : Nat.land n (Nat.pow 2 k - 1) = n % Nat.pow 2 k :=
    Nat.and_two_pow_sub_one_eq_mod n k
  rw [hLand]
  have hModLt : n % Nat.pow 2 k < Nat.pow 2 64 :=
    Nat.lt_trans (Nat.mod_lt n (Nat.pow_pos (by decide))) hPowLt
  have h128R : n % Nat.pow 2 k < Nat.pow 2 128 := Nat.lt_trans hModLt (by decide)
  rw [truncateBits_of_toNat_lt (by rw [bv_toNat_ofNat_of_lt h128R]; exact hModLt)]

private theorem specPosition_ge3 (index layer : Nat) (h0 : layer ≠ 0) (h1 : layer ≠ 1) (h2 : layer ≠ 2) :
    specPosition index layer = (index / Nat.pow 2 28, 0) := by
  cases layer with
  | zero => exact False.elim (h0 rfl)
  | succ l1 =>
    cases l1 with
    | zero => exact False.elim (h1 rfl)
    | succ l2 =>
      cases l2 with
      | zero => exact False.elim (h2 rfl)
      | succ l3 =>
        dsimp only [specPosition, LAYERS, List.take, listNatSum, listGetD]
        have hPow0 : Nat.pow 2 0 = 1 := rfl
        have hNil : List.take l3 ([] : List Nat) = [] := by cases l3 <;> rfl
        rw [hNil, hPow0, Nat.div_one, Nat.mod_one]; rfl

private theorem specPosition_bounds (index layer : Nat) (hLt : index < Nat.pow 2 64) :
    (specPosition index layer).1 < Nat.pow 2 64 ∧
    (specPosition index layer).2 < Nat.pow 2 64 := by
  cases layer with
  | zero =>
    have hEq : specPosition index 0 = (index / Nat.pow 2 5, index % Nat.pow 2 5) := by
      dsimp only [specPosition, LAYERS, List.take, listNatSum, listGetD]
      have hPow0 : Nat.pow 2 0 = 1 := rfl
      rw [hPow0, Nat.div_one]
    rw [hEq]
    exact ⟨Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hLt,
           Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩
  | succ l1 =>
    cases l1 with
    | zero =>
      have hEq : specPosition index 1 = ((index / Nat.pow 2 5) / Nat.pow 2 5, (index / Nat.pow 2 5) % Nat.pow 2 5) := rfl
      rw [hEq]
      exact ⟨Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hLt),
             Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩
    | succ l2 =>
      cases l2 with
      | zero =>
        have hEq : specPosition index 2 = ((index / Nat.pow 2 10) / Nat.pow 2 18, (index / Nat.pow 2 10) % Nat.pow 2 18) := rfl
        rw [hEq]
        exact ⟨Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hLt),
               Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩
      | succ l3 =>
        rw [specPosition_ge3 index (l3 + 3) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)]
        exact ⟨Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hLt, by change 0 < Nat.pow 2 64; decide⟩

private theorem pos_checkArgs {idxBits layBits : BitVec 128}
    (hIdx : idxBits.toNat < Nat.pow 2 64) (hLay : layBits.toNat < Nat.pow 2 64) :
    checkArgsMatchV2
      [.scalar ⟨.isize, false, idxBits⟩, .scalar ⟨.isize, false, layBits⟩]
      posArgTys = true := by
  dsimp only [posArgTys, checkArgsMatchV2]
  have h0 := checkValV2_unsigned_of_lt (w := .isize) hIdx
  have h1 := checkValV2_unsigned_of_lt (w := .isize) hLay
  have hEqBv : ∀ bv : BitVec 128, bv = BitVec.ofNat 128 bv.toNat := fun bv =>
    bitVec_eq_of_toNat_eq (bv_toNat_ofNat_of_lt bv.isLt).symm
  rw [hEqBv idxBits, hEqBv layBits, h0, h1]; rfl

private theorem pos_cut_concretize_branch {args : List Val} {base : MemoryState}
    {fr : SymFrameV2} {retSv : SymValV2} {v0 v1 retVal : Val}
    (hToList : BinChunkTree.toList fr.locals =
      .val retSv :: .val (.arg 0) :: .val (.arg 1) :: List.replicate 18 .dead)
    (hArgs : args = [v0, v1])
    (hRet : retSv.evalFrom args base = some retVal) :
    ∃ ls, concretizeLocalsV2From args base fr.locals = some ls ∧
      Trusted.MirSemantics.getElem? ls 0 = some (.immediate (some retVal)) ∧
      deallocateFrameLocalsV2 base ls = .ok base := by
  have hSl0 : (SymSlotV2.val retSv).concretizeFrom args base = some (.immediate (some retVal)) := by
    dsimp only [SymSlotV2.concretizeFrom]; rw [hRet]
  have hSlA0 : (SymSlotV2.val (.arg 0)).concretizeFrom args base = some (.immediate (some v0)) := by
    dsimp only [SymSlotV2.concretizeFrom]; rw [SymValV2.evalFrom_arg, hArgs]; rfl
  have hSlA1 : (SymSlotV2.val (.arg 1)).concretizeFrom args base = some (.immediate (some v1)) := by
    dsimp only [SymSlotV2.concretizeFrom]; rw [SymValV2.evalFrom_arg, hArgs]; rfl
  have hConc : concretizeLocalsV2From args base fr.locals =
      some (.immediate (some retVal) :: .immediate (some v0) :: .immediate (some v1) ::
            List.replicate 18 .dead) := by
    unfold concretizeLocalsV2From
    rw [binTreeToListMapOpt_eq_listMapOpt, hToList]
    exact listMapOpt_symSlot_cons _ _ _ _ hSl0
      (listMapOpt_symSlot_cons _ _ _ _ hSlA0
      (listMapOpt_symSlot_cons _ _ _ _ hSlA1
        (listMapOpt_symSlot_replicate_dead args base 18)))
  exact ⟨_, hConc, rfl, deallocateFrameLocalsV2_of_concretize hConc⟩

private theorem pos_wp_at_ret {p : Program} {cm : CallerMemory} {base : MemoryState}
    {idxBits layBits : BitVec 128}
    (hBody : Trusted.MirSemantics.getElem? p.bodies 2 = some Captured.body_2)
    (hCM : validCallerMemory cm = true)
    (hBaseScope : memInCallerScope cm base)
    (hIdxLt : idxBits.toNat < Nat.pow 2 64)
    (hLayLt : layBits.toNat < Nat.pow 2 64)
    (hLayWf : (ScalarVal.mk .isize false layBits).wf = true) :
    let args : List Val := [.scalar ⟨.isize, false, idxBits⟩, .scalar ⟨.isize, false, layBits⟩]
    let pos := specPosition idxBits.toNat layBits.toNat
    ∃ fuel, wpReachV2 p
      (fun s => ∃ ls, s = stateV2 (frameV2 2 5 0 ls) cm base ∧
        Trusted.MirSemantics.getElem? ls 0 =
          some (.immediate (some (.tuple [usizeVal pos.1, usizeVal pos.2]))) ∧
        deallocateFrameLocalsV2 base ls = .ok base)
      fuel
      (stateV2 (frameV2 2 0 0 (initLocalsLoop Captured.body_2 args 0 Captured.body_2.locals)) cm base) := by
  intro args pos
  have hMatch := pos_checkArgs hIdxLt hLayLt
  have hArgLen : ∀ k, k < Captured.body_2.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? args k = some v := by
    intro k hk
    cases k with | zero => exact ⟨_, rfl⟩ | succ k1 =>
    cases k1 with | zero => exact ⟨_, rfl⟩ | succ k2 =>
    exact False.elim (Nat.not_lt_zero k2 (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))
  let expected := Val.tuple [usizeVal pos.1, usizeVal pos.2]
  let stopP : State → Prop := fun s =>
    ∃ ls, s = stateV2 (frameV2 2 5 0 ls) cm base ∧
      Trusted.MirSemantics.getElem? ls 0 = some (.immediate (some expected)) ∧
      deallocateFrameLocalsV2 base ls = .ok base
  let onCB : BasicBlockId → FrameState → MemoryState → Prop := fun _ fr ms =>
    stopP (stateV2 fr cm ms)
  have hConc0 := initSymFrameV2_concretizeFrom (defId := 2) (body := Captured.body_2) (base := base) hArgLen
  refine symExecTreeV2WithTrees_wpUntilOkV2 (p := p) (body := Captured.body_2)
    (q := ⟨args, cm⟩) (base := base) (cuts := posRetCuts) (stop := stopP)
    (post := fun _ => False) (onCutBlock := onCB) (onCutCall := fun _ _ _ _ _ _ => False)
    hCM hBaseScope
    (fun _ fr ms h => ⟨0, wpUntilV2_stop h⟩)
    (fun _ _ _ _ _ _ h => False.elim h)
    hBody rfl (initSymFrameV2_locals_wf 2 Captured.body_2) hConc0 pos_cut_tree ?_
  have hEv0 : (SymValV2.arg 0).evalFrom args base = some (usizeVal idxBits.toNat) := by
    rw [SymValV2.evalFrom_arg]; dsimp only [args, usizeVal]
    apply congrArg some; apply congrArg Val.scalar; apply congrArg (ScalarVal.mk .isize false)
    apply bitVec_eq_of_toNat_eq
    exact (bv_toNat_ofNat_of_lt (Nat.lt_trans hIdxLt (by decide))).symm
  have hEv1 : (SymValV2.arg 1).evalFrom args base = some (.scalar ⟨.isize, false, layBits⟩) := by
    rw [SymValV2.evalFrom_arg]; rfl
  have hTruncLay : truncateBits .isize layBits = layBits := beq_iff_eq.mp hLayWf
  have hPairEval : ∀ (s1 s2 : SymValV2) (v1 v2 : Val),
      s1.evalFrom args base = some v1 →
      s2.evalFrom args base = some v2 →
      (SymValV2.structVal Captured.ty_1 [s1, s2]).evalFrom args base = some (Val.tuple [v1, v2]) := by
    intro s1 s2 v1 v2 h1 h2
    rw [SymValV2.evalFrom_structVal,
        evalSymValsV2From_cons _ _ _ _ _ _ h1
          (evalSymValsV2From_cons _ _ _ _ _ _ h2 (evalSymValsV2From_nil _ _))]
  have hCaseEq : ∀ k : Nat, k < 3 →
      (truncateBits .isize layBits == truncateBits .isize (BitVec.ofNat 128 k)) =
      (layBits.toNat == k) := by
    intro k hk
    have hK64 : k < Nat.pow 2 64 := Nat.lt_trans hk (by decide)
    have hK128 : k < Nat.pow 2 128 := Nat.lt_trans hk (by decide)
    rw [hTruncLay, truncateBits_of_toNat_lt (by rw [bv_toNat_ofNat_of_lt hK128]; exact hK64)]
    cases hEq : (layBits.toNat == k) with
    | true =>
      have hkEq := Nat.eq_of_beq_eq_true hEq
      have hBv : layBits = BitVec.ofNat 128 k := by
        apply bitVec_eq_of_toNat_eq; rw [bv_toNat_ofNat_of_lt hK128]; exact hkEq
      rw [hBv]; exact beq_self_eq_true _
    | false =>
      cases hB : (layBits == BitVec.ofNat 128 k) with
      | false => rfl
      | true =>
        have hBv := beq_iff_eq.mp hB
        have hN : layBits.toNat = k := by rw [hBv, bv_toNat_ofNat_of_lt hK128]
        rw [hN, beq_self_eq_true] at hEq; cases hEq
  refine ⟨symObsCheckValOnly_sound hMatch pos_cut_obs_ok.1, ⟨.isize, false, layBits⟩,
          hEv1, rfl, rfl, hLayWf, ?_⟩
  dsimp only [SymTreeHoldsV2From, SymTreeHoldsV2]
  rw [hCaseEq 0 (by decide)]
  cases hC0 : (layBits.toNat == 0) with
  | true =>
    have hL0 := Nat.eq_of_beq_eq_true hC0
    have hPos0 : pos = (idxBits.toNat / Nat.pow 2 5, idxBits.toNat % Nat.pow 2 5) := by
      dsimp only [pos]; rw [hL0]
      dsimp only [specPosition, LAYERS, List.take, listNatSum, listGetD]
      have hPow0 : Nat.pow 2 0 = 1 := rfl
      rw [hPow0, Nat.div_one]
    have hEvRet : posBranch0Sv.evalFrom args base = some expected := by
      dsimp only [expected]; rw [hPos0]
      exact hPairEval _ _ _ _ (eval_usize_shr hEv0 hIdxLt (by decide))
        (eval_usize_and_mask 5 hEv0 hIdxLt (by decide))
    let ⟨lsEnd, hConcEnd, hLs0, hDealloc⟩ :=
      pos_cut_concretize_branch (fr := posCutFrame 1) rfl rfl hEvRet
    refine ⟨symObsCheckValOnly_sound hMatch pos_cut_obs_ok.2.1,
            base, frameV2 2 5 0 lsEnd, rfl, ?_, lsEnd, rfl, hLs0, hDealloc⟩
    dsimp only [SymFrameV2.concretizeFrom]
    have hM1 : (posCutFrame 1).defId = 2 ∧ (posCutFrame 1).blockIdx = 5 ∧ (posCutFrame 1).stmtIdx = 0 := ⟨rfl, rfl, rfl⟩
    rw [hConcEnd, hM1.1, hM1.2.1, hM1.2.2]
  | false =>
    rw [hCaseEq 1 (by decide)]
    cases hC1 : (layBits.toNat == 1) with
    | true =>
      have hL1 := Nat.eq_of_beq_eq_true hC1
      have hPos1 : pos = ((idxBits.toNat / Nat.pow 2 5) / Nat.pow 2 5, (idxBits.toNat / Nat.pow 2 5) % Nat.pow 2 5) := by
        dsimp only [pos]; rw [hL1]; rfl
      have hEvE := eval_usize_shr hEv0 hIdxLt (shift := 5) (by decide)
      have hELt : idxBits.toNat / Nat.pow 2 5 < Nat.pow 2 64 :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hIdxLt
      have hEvRet : posBranch1Sv.evalFrom args base = some expected := by
        dsimp only [expected]; rw [hPos1]
        exact hPairEval _ _ _ _ (eval_usize_shr hEvE hELt (by decide))
          (eval_usize_and_mask 5 hEvE hELt (by decide))
      let ⟨lsEnd, hConcEnd, hLs0, hDealloc⟩ :=
        pos_cut_concretize_branch (fr := posCutFrame 2) rfl rfl hEvRet
      refine ⟨symObsCheckValOnly_sound hMatch pos_cut_obs_ok.2.2.1,
              base, frameV2 2 5 0 lsEnd, rfl, ?_, lsEnd, rfl, hLs0, hDealloc⟩
      dsimp only [SymFrameV2.concretizeFrom]
      have hM2 : (posCutFrame 2).defId = 2 ∧ (posCutFrame 2).blockIdx = 5 ∧ (posCutFrame 2).stmtIdx = 0 := ⟨rfl, rfl, rfl⟩
      rw [hConcEnd, hM2.1, hM2.2.1, hM2.2.2]
    | false =>
      rw [hCaseEq 2 (by decide)]
      cases hC2 : (layBits.toNat == 2) with
      | true =>
        have hL2 := Nat.eq_of_beq_eq_true hC2
        have hPos2 : pos = ((idxBits.toNat / Nat.pow 2 10) / Nat.pow 2 18, (idxBits.toNat / Nat.pow 2 10) % Nat.pow 2 18) := by
          dsimp only [pos]; rw [hL2]; rfl
        have hEvE := eval_usize_shr hEv0 hIdxLt (shift := 10) (by decide)
        have hELt : idxBits.toNat / Nat.pow 2 10 < Nat.pow 2 64 :=
          Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hIdxLt
        have hEvRet : posBranch2Sv.evalFrom args base = some expected := by
          dsimp only [expected]; rw [hPos2]
          exact hPairEval _ _ _ _ (eval_usize_shr hEvE hELt (by decide))
            (eval_usize_and_mask 18 hEvE hELt (by decide))
        let ⟨lsEnd, hConcEnd, hLs0, hDealloc⟩ :=
          pos_cut_concretize_branch (fr := posCutFrame 3) rfl rfl hEvRet
        refine ⟨symObsCheckValOnly_sound hMatch pos_cut_obs_ok.2.2.2.1,
                base, frameV2 2 5 0 lsEnd, rfl, ?_, lsEnd, rfl, hLs0, hDealloc⟩
        dsimp only [SymFrameV2.concretizeFrom]
        have hM3 : (posCutFrame 3).defId = 2 ∧ (posCutFrame 3).blockIdx = 5 ∧ (posCutFrame 3).stmtIdx = 0 := ⟨rfl, rfl, rfl⟩
        rw [hConcEnd, hM3.1, hM3.2.1, hM3.2.2]
      | false =>
        have hNe0 : layBits.toNat ≠ 0 := fun h => by rw [h] at hC0; cases hC0
        have hNe1 : layBits.toNat ≠ 1 := fun h => by rw [h] at hC1; cases hC1
        have hNe2 : layBits.toNat ≠ 2 := fun h => by rw [h] at hC2; cases hC2
        have hPosG : pos = (idxBits.toNat / Nat.pow 2 28, 0) :=
          specPosition_ge3 idxBits.toNat layBits.toNat hNe0 hNe1 hNe2
        have hEvRet : posBranchOtherSv.evalFrom args base = some expected := by
          dsimp only [expected]; rw [hPosG]
          exact hPairEval _ _ _ _ (eval_usize_shr hEv0 hIdxLt (by decide))
            (SymValV2.evalFrom_conc args base _)
        let ⟨lsEnd, hConcEnd, hLs0, hDealloc⟩ :=
          pos_cut_concretize_branch (fr := posCutFrame 4) rfl rfl hEvRet
        refine ⟨symObsCheckValOnly_sound hMatch pos_cut_obs_ok.2.2.2.2,
                base, frameV2 2 5 0 lsEnd, rfl, ?_, lsEnd, rfl, hLs0, hDealloc⟩
        dsimp only [SymFrameV2.concretizeFrom]
        have hM4 : (posCutFrame 4).defId = 2 ∧ (posCutFrame 4).blockIdx = 5 ∧ (posCutFrame 4).stmtIdx = 0 := ⟨rfl, rfl, rfl⟩
        rw [hConcEnd, hM4.1, hM4.2.1, hM4.2.2]

private theorem pos_verified (q : Query) (hValid : ValidEntryArgsV2 Captured.body_2 q) :
    ∃ (index layer : ScalarVal),
      q.args = [.scalar index, .scalar layer] ∧
      let pos := specPosition index.bits.toNat layer.bits.toNat
      WellFormedV2 (entryProgForBody Captured.program 2) q ∧
      returnsExact Captured.program 2 q
        ⟨.tuple [usizeVal pos.1, usizeVal pos.2], q.callerMem⟩ := by
  have hArgTys : (Captured.body_2.locals.drop 1).take Captured.body_2.argumentCount = posArgTys := rfl
  have hMatch : checkArgsMatchV2 q.args posArgTys = true := by rw [← hArgTys]; exact hValid.2.1
  rcases q with ⟨args, cm⟩
  cases args with | nil => cases hMatch | cons a0 r1 =>
  have hP0 := (Bool.and_eq_true _ _).mp hMatch
  cases r1 with | nil => cases hP0.2 | cons a1 r2 =>
  have hP1 := (Bool.and_eq_true _ _).mp hP0.2
  cases r2 with | cons _ _ => cases hP1.2 | nil =>
  let ⟨idxBits, hE0, hIdxLt, _⟩ := checkValV2_uint_inv hP0.1
  let ⟨layBits, hE1, hLayLt, hLayWf⟩ := checkValV2_uint_inv hP1.1
  subst hE0; subst hE1
  refine ⟨⟨.isize, false, idxBits⟩, ⟨.isize, false, layBits⟩, rfl, ?_⟩
  let pos := specPosition idxBits.toNat layBits.toNat
  let expected := Val.tuple [usizeVal pos.1, usizeVal pos.2]
  let args0 : List Val := [.scalar ⟨.isize, false, idxBits⟩, .scalar ⟨.isize, false, layBits⟩]
  let ctx : BodyCtx := ⟨Captured.program, 2, Captured.body_2⟩
  have hInit := ctx.initStateV2_ok_frameV2 rfl rfl hValid rfl
  let ⟨_, hWp⟩ := pos_wp_at_ret (p := entryProgForBody Captured.program 2)
    rfl hValid.1 (memInCallerScope_entry cm) hIdxLt hLayLt hLayWf
  have hRuns : RunsV2 (entryProgForBody Captured.program 2)
      (fun o => o = .returned ⟨expected, cm⟩)
      (stateV2 (frameV2 2 0 0 (initLocalsLoop Captured.body_2 args0 0 Captured.body_2.locals))
        cm (entryMemoryWithCaller cm)) := by
    refine wpUntilV2_to_runsV2 ⟨_, wpUntilV2_mono (fun _ h => h) (fun _ h => False.elim h) (fun _ h => h) hWp⟩ ?_
    intro s ⟨ls, hS, hLs0, _⟩
    rw [hS]
    exact runsV2_done (evalStepV2_return_entry_any hValid.1 rfl rfl rfl rfl rfl rfl rfl hLs0 rfl rfl) rfl
  let ⟨_, hExec⟩ := execProgV2_of_runsV2 hInit hRuns
  let ⟨hWfRes, hBeh, hNdiv, hPost⟩ := spec_and_behaviorV2_of_exec_eq hExec
  exact ⟨hWfRes, hNdiv, hBeh, hPost (fun o => o = .returned ⟨expected, cm⟩) rfl⟩

private theorem pos_callee_returns {p : Program} {dst : Place} {t : BasicBlockId}
    {stack : List FrameState} {cm : CallerMemory} {base : MemoryState}
    {idxBits layBits : BitVec 128}
    (hBody : Trusted.MirSemantics.getElem? p.bodies 2 = some Captured.body_2)
    (hCM : validCallerMemory cm = true)
    (hBaseScope : memInCallerScope cm base)
    (hIdxLt : idxBits.toNat < Nat.pow 2 64)
    (hLayLt : layBits.toNat < Nat.pow 2 64)
    (hLayWf : (ScalarVal.mk .isize false layBits).wf = true) :
    let args : List Val := [.scalar ⟨.isize, false, idxBits⟩, .scalar ⟨.isize, false, layBits⟩]
    let pos := specPosition idxBits.toNat layBits.toNat
    let expected := Val.tuple [usizeVal pos.1, usizeVal pos.2]
    ∃ fuel, wpUntilV2 p
      (CalleeReturnsV2 p 2 dst t stack cm (fun r memD => r = expected ∧ memD = base))
      (fun _ => False) (fun _ => False) fuel
      (mkStateV2 (calleeFrameV2 2
        (initLocalsLoop Captured.body_2 args 0 Captured.body_2.locals) dst t :: stack) cm base) := by
  intro args pos expected
  have hClean : bodyIsCleanLeafV2 Captured.body_2 = true := rfl
  let ⟨fuel, hWp⟩ := pos_wp_at_ret hBody hCM hBaseScope hIdxLt hLayLt hLayWf
  have hLift := wpReachV2_lift_callee (dst := dst) (t := t) (stack := stack) hBody hClean rfl rfl hWp
  refine ⟨fuel, wpUntilV2_mono ?_ (fun _ h => h) (fun _ h => h) hLift⟩
  intro s ⟨frEnd, mEnd, hS, _, _, ls, hFr, hLs0, hDealloc⟩
  cases hFr
  rw [hS]
  refine ⟨setRetMeta (some dst) (some t) (frameV2 2 5 0 ls), Captured.body_2,
    _, Captured.ty_1, expected, base,
    rfl, rfl, rfl, rfl, ?_, hBody, rfl, rfl, rfl, rfl, rfl, rfl, hLs0, hDealloc, rfl, rfl, rfl, rfl⟩
  unfold activeFrameBody; exact hBody

/-! ## Body 3: `verify::position` -/

private abbrev positionArgTys : List MirTy :=
  [.ref .shared (.array tyU8 18), tyUsize, tyUsize]

private abbrev positionBb1ArgTys : List MirTy :=
  [.ref .shared (.array tyU8 18), tyUsize, tyUsize, Captured.ty_1]

private abbrev positionCallCuts : SymCutConfigV2 := ⟨[], [], [(0, 5)]⟩

private noncomputable def positionCutFrame : SymFrameV2 :=
  match symExecTreeV2 Captured.body_3 positionCallCuts 16 (initSymFrameV2 3 Captured.body_3) [] with
  | .ok (.cutBlock 0 fr _) => fr
  | _ => initSymFrameV2 3 Captured.body_3

private noncomputable def positionCutObs : List SymObligationV2 :=
  match symExecTreeV2 Captured.body_3 positionCallCuts 16 (initSymFrameV2 3 Captured.body_3) [] with
  | .ok (.cutBlock 0 _ obs) => obs
  | _ => []

private theorem position_cut_tree :
    symExecTreeV2 Captured.body_3 positionCallCuts 16 (initSymFrameV2 3 Captured.body_3) [] =
      .ok (.cutBlock 0 positionCutFrame positionCutObs) := rfl

private theorem position_cut_obs_ok :
    symObsCheckValOnly positionArgTys positionCutObs = true := rfl

private theorem position_cut_meta :
    positionCutFrame.defId = 3 ∧
    positionCutFrame.blockIdx = 0 ∧
    positionCutFrame.stmtIdx = 5 ∧
    positionCutFrame.mem = .entry :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem position_cut_toList :
    BinChunkTree.toList positionCutFrame.locals =
      [ .uninit Captured.ty_0,
        .val (.arg 0), .val (.arg 1), .val (.arg 2),
        .dead, .dead, .uninit Captured.ty_1,
        .val (.arg 1), .val (.arg 2),
        .dead, .dead, .dead, .dead ] := rfl

private noncomputable def positionBb1StartFrame : SymFrameV2 :=
  { defId := 3
    blockIdx := 1
    stmtIdx := 0
    locals := binTreeOfList
      [ .uninit Captured.ty_0,
        .val (.arg 0), .val (.arg 1), .val (.arg 2),
        .dead, .dead, .val (.arg 3),
        .uninit tyUsize, .uninit tyUsize,
        .dead, .dead, .dead, .dead ]
    mem := .entry }

private abbrev positionBb1RetSv : SymValV2 :=
  .structVal Captured.ty_0
    [ .arg 0, .arg 2, .projField 0 (.arg 3), .projField 1 (.arg 3) ]

private noncomputable def positionBb1Obs : List SymObligationV2 :=
  match symExecTreeV2 Captured.body_3 SymCutConfigV2.empty 40 positionBb1StartFrame [] with
  | .ok (.ret _ _ obs _) => obs
  | _ => []

private theorem position_bb1_tree :
    symExecTreeV2 Captured.body_3 SymCutConfigV2.empty 40 positionBb1StartFrame [] =
      .ok (.ret Captured.ty_0 positionBb1RetSv positionBb1Obs .entry) := rfl

private theorem position_bb1_obs_ok :
    symObsCheckEntry positionBb1ArgTys positionBb1Obs = true := rfl

private theorem position_verified (q : Query) (hValid : ValidEntryArgsV2 Captured.body_3 q) :
    ∃ (pRef : PtrVal) (index layer : ScalarVal),
      q.args = [.ptr pRef, .scalar index, .scalar layer] ∧
      let pos := specPosition index.bits.toNat layer.bits.toNat
      WellFormedV2 (entryProgForBody Captured.program 3) q ∧
      returnsExact Captured.program 3 q
        ⟨.tuple [.ptr pRef, .scalar layer, usizeVal pos.1, usizeVal pos.2],
         q.callerMem⟩ := by
  have hArgTys : (Captured.body_3.locals.drop 1).take Captured.body_3.argumentCount = positionArgTys := rfl
  have hMatch : checkArgsMatchV2 q.args positionArgTys = true := by rw [← hArgTys]; exact hValid.2.1
  have hRefs0 : refsValidInMemList (entryMemoryWithCaller q.callerMem) positionArgTys q.args = true := by
    have hR := hValid.2.2.1
    rw [hArgTys] at hR
    exact hR
  have hSpans0 : spansPairwiseDisjoint (valueAccessSpansList (entryMemoryWithCaller q.callerMem) positionArgTys q.args) = true := by
    have hS := hValid.2.2.2.1
    rw [hArgTys] at hS
    exact hS
  rcases q with ⟨args, cm⟩
  cases args with | nil => cases hMatch | cons a0 r1 =>
  have hP0 := (Bool.and_eq_true _ _).mp hMatch
  cases r1 with | nil => cases hP0.2 | cons a1 r2 =>
  have hP1 := (Bool.and_eq_true _ _).mp hP0.2
  cases r2 with | nil => cases hP1.2 | cons a2 r3 =>
  have hP2 := (Bool.and_eq_true _ _).mp hP1.2
  cases r3 with | cons _ _ => cases hP2.2 | nil =>
  let ⟨pRef, hEqP, _⟩ := checkValV2_ref_array_inv hP0.1
  let ⟨idxBits, hEqI, hIdxLt, _⟩ := checkValV2_uint_inv hP1.1
  let ⟨layBits, hEqL, hLayLt, hLayWf⟩ := checkValV2_uint_inv hP2.1
  subst hEqP; subst hEqI; subst hEqL
  refine ⟨pRef, ⟨.isize, false, idxBits⟩, ⟨.isize, false, layBits⟩, rfl, ?_⟩
  let args0 : List Val := [.ptr pRef, .scalar ⟨.isize, false, idxBits⟩, .scalar ⟨.isize, false, layBits⟩]
  let base := entryMemoryWithCaller cm
  let pos := specPosition idxBits.toNat layBits.toNat
  let coordsVal : Val := .tuple [usizeVal pos.1, usizeVal pos.2]
  let expected : Val := .tuple [.ptr pRef, .scalar ⟨.isize, false, layBits⟩, usizeVal pos.1, usizeVal pos.2]
  let p3 := entryProgForBody Captured.program 3
  let ctx : BodyCtx := ⟨Captured.program, 3, Captured.body_3⟩
  have hInit := ctx.initStateV2_ok_frameV2 rfl rfl hValid rfl
  have hArgLen : ∀ k, k < Captured.body_3.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? args0 k = some v := by
    intro k hk
    cases k with | zero => exact ⟨_, rfl⟩ | succ k1 =>
    cases k1 with | zero => exact ⟨_, rfl⟩ | succ k2 =>
    cases k2 with | zero => exact ⟨_, rfl⟩ | succ k3 =>
    exact False.elim (Nat.not_lt_zero k3 (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
      (Nat.lt_of_succ_lt_succ hk))))
  let lsCall : List LocalSlot :=
    [ .immediate none,
      .immediate (some (.ptr pRef)),
      .immediate (some (.scalar ⟨.isize, false, idxBits⟩)),
      .immediate (some (.scalar ⟨.isize, false, layBits⟩)),
      .dead, .dead, .immediate none,
      .immediate (some (.scalar ⟨.isize, false, idxBits⟩)),
      .immediate (some (.scalar ⟨.isize, false, layBits⟩)),
      .dead, .dead, .dead, .dead ]
  let lsAfterArgs : List LocalSlot :=
    [ .immediate none,
      .immediate (some (.ptr pRef)),
      .immediate (some (.scalar ⟨.isize, false, idxBits⟩)),
      .immediate (some (.scalar ⟨.isize, false, layBits⟩)),
      .dead, .dead, .immediate none,
      .immediate none, .immediate none,
      .dead, .dead, .dead, .dead ]
  let lsBb1 : List LocalSlot :=
    [ .immediate none,
      .immediate (some (.ptr pRef)),
      .immediate (some (.scalar ⟨.isize, false, idxBits⟩)),
      .immediate (some (.scalar ⟨.isize, false, layBits⟩)),
      .dead, .dead, .immediate (some coordsVal),
      .immediate none, .immediate none,
      .dead, .dead, .dead, .dead ]
  have hConc0 := initSymFrameV2_concretizeFrom (defId := 3) (body := Captured.body_3) (base := base) hArgLen
  have hConcCall : concretizeLocalsV2From args0 base positionCutFrame.locals = some lsCall := by
    unfold concretizeLocalsV2From
    rw [binTreeToListMapOpt_eq_listMapOpt, position_cut_toList]
    exact listMapOpt_symSlot_cons _ _ _ _ rfl
      (listMapOpt_symSlot_cons _ _ _ _ (by dsimp only [SymSlotV2.concretizeFrom]; rw [SymValV2.evalFrom_arg]; rfl)
      (listMapOpt_symSlot_cons _ _ _ _ (by dsimp only [SymSlotV2.concretizeFrom]; rw [SymValV2.evalFrom_arg]; rfl)
      (listMapOpt_symSlot_cons _ _ _ _ (by dsimp only [SymSlotV2.concretizeFrom]; rw [SymValV2.evalFrom_arg]; rfl)
      (listMapOpt_symSlot_cons _ _ _ _ rfl
      (listMapOpt_symSlot_cons _ _ _ _ rfl
      (listMapOpt_symSlot_cons _ _ _ _ rfl
      (listMapOpt_symSlot_cons _ _ _ _ (by dsimp only [SymSlotV2.concretizeFrom]; rw [SymValV2.evalFrom_arg]; rfl)
      (listMapOpt_symSlot_cons _ _ _ _ (by dsimp only [SymSlotV2.concretizeFrom]; rw [SymValV2.evalFrom_arg]; rfl)
      (listMapOpt_symSlot_cons _ _ _ _ rfl
      (listMapOpt_symSlot_cons _ _ _ _ rfl
      (listMapOpt_symSlot_cons _ _ _ _ rfl
      (listMapOpt_symSlot_cons _ _ _ _ rfl rfl))))))))))))
  have hRefP : refsValidInMem base (.ref .shared (.array tyU8 18)) (.ptr pRef) = true := by
    have hP := (Bool.and_eq_true _ _).mp hRefs0
    exact hP.1
  have hSpP : spansPairwiseDisjoint (valueAccessSpans base (.ref .shared (.array tyU8 18)) (.ptr pRef)) = true := by
    change spansPairwiseDisjoint
      (if !tyListHasNestedHeapHandleV2 positionArgTys then
        refAccessSpansList positionArgTys args0
       else
        nestedOwnedAccessSpansList base positionArgTys args0 ++ refAccessSpansList positionArgTys args0) = true at hSpans0
    have hN : (!tyListHasNestedHeapHandleV2 positionArgTys) = true := rfl
    rw [hN, ite_bool_true rfl] at hSpans0
    change spansPairwiseDisjoint (refAccessSpans (.ref .shared (.array tyU8 18)) (.ptr pRef) ++ ([] ++ ([] ++ []))) = true at hSpans0
    rw [List.append_nil, List.append_nil, List.append_nil] at hSpans0
    exact hSpans0
  have hPost : ∃ fuel, wpUntilOkV2 p3 (fun _ => False) (fun o => o = .returned ⟨expected, cm⟩) fuel
      (stateV2 (frameV2 3 0 5 lsCall) cm base) := by
    have hCall : evalStepV2 p3 (mkStateV2 [frameV2 3 0 5 lsCall] cm base) =
        .step (mkStateV2
          [calleeFrameV2 2
            (initLocalsLoop Captured.body_2
              [.scalar ⟨.isize, false, idxBits⟩, .scalar ⟨.isize, false, layBits⟩]
              0 Captured.body_2.locals)
            ⟨6, []⟩ 1,
           frameV2 3 0 5 lsAfterArgs] cm base) :=
      evalStepV2_call_ok (p := p3) (caller := frameV2 3 0 5 lsCall) (rest := []) (cm := cm)
        (mem := base) (mem1 := base) (body := Captured.body_3) (calleeBody := Captured.body_2)
        (dstTy := Captured.ty_1) (retTy := Captured.ty_1)
        (typedArgs := [(tyUsize, .scalar ⟨.isize, false, idxBits⟩),
                       (tyUsize, .scalar ⟨.isize, false, layBits⟩)])
        (locals1 := lsAfterArgs) (dslot := .immediate none)
        rfl rfl rfl rfl rfl (fun _ h => by cases h) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun h => by cases h) rfl (pos_checkArgs hIdxLt hLayLt) rfl rfl
    have hSum := pos_callee_returns (p := p3) (dst := ⟨6, []⟩) (t := 1)
      (stack := [frameV2 3 0 5 lsAfterArgs]) (cm := cm) (base := base)
      rfl hValid.1 (memInCallerScope_entry cm) hIdxLt hLayLt hLayWf
    refine wpUntilV2_call (p := p3) hCall rfl rfl rfl rfl rfl rfl
      (let ⟨f, hf⟩ := hSum; ⟨f, wpUntilV2_mono (fun _ h => h) (fun _ h => False.elim h) (fun _ h => h) hf⟩) ?_
    intro r memD ⟨hR, hM⟩
    subst hR; subst hM
    let args1 : List Val := [.ptr pRef, .scalar ⟨.isize, false, idxBits⟩,
                             .scalar ⟨.isize, false, layBits⟩, coordsVal]
    have hPosBnd := specPosition_bounds idxBits.toNat layBits.toNat hIdxLt
    have hChkCoords : checkValV2 coordsVal Captured.ty_1 = true := by
      dsimp only [coordsVal, Captured.ty_1]
      rw [checkValV2_struct_eq, checkValV2List_eq_checkArgsMatchV2]
      dsimp only [checkArgsMatchV2]
      rw [checkValV2_usizeVal hPosBnd.1, checkValV2_usizeVal hPosBnd.2]; rfl
    refine ⟨lsBb1, base, writePlaceV2_imm_ok hChkCoords rfl rfl, ?_⟩
    have hMatch1 : checkArgsMatchV2 args1 positionBb1ArgTys = true := by
      dsimp only [args1, positionBb1ArgTys, checkArgsMatchV2]
      rw [hP0.1, hP1.1, hP2.1, hChkCoords]; rfl
    have hRefs1 : refsValidInMemList base positionBb1ArgTys args1 = true := by
      dsimp only [args1, positionBb1ArgTys, refsValidInMemList]
      rw [hRefP]; rfl
    have hConcBb1 : concretizeLocalsV2From args1 base positionBb1StartFrame.locals = some lsBb1 := by
      unfold concretizeLocalsV2From
      rw [binTreeToListMapOpt_eq_listMapOpt]
      have hL : BinChunkTree.toList positionBb1StartFrame.locals =
          [ .uninit Captured.ty_0,
            .val (.arg 0), .val (.arg 1), .val (.arg 2),
            .dead, .dead, .val (.arg 3),
            .uninit tyUsize, .uninit tyUsize,
            .dead, .dead, .dead, .dead ] := rfl
      rw [hL]
      exact listMapOpt_symSlot_cons _ _ _ _ rfl
        (listMapOpt_symSlot_cons _ _ _ _ (by dsimp only [SymSlotV2.concretizeFrom]; rw [SymValV2.evalFrom_arg]; rfl)
        (listMapOpt_symSlot_cons _ _ _ _ (by dsimp only [SymSlotV2.concretizeFrom]; rw [SymValV2.evalFrom_arg]; rfl)
        (listMapOpt_symSlot_cons _ _ _ _ (by dsimp only [SymSlotV2.concretizeFrom]; rw [SymValV2.evalFrom_arg]; rfl)
        (listMapOpt_symSlot_cons _ _ _ _ rfl
        (listMapOpt_symSlot_cons _ _ _ _ rfl
        (listMapOpt_symSlot_cons _ _ _ _ (by dsimp only [SymSlotV2.concretizeFrom]; rw [SymValV2.evalFrom_arg]; rfl)
        (listMapOpt_symSlot_cons _ _ _ _ rfl
        (listMapOpt_symSlot_cons _ _ _ _ rfl
        (listMapOpt_symSlot_cons _ _ _ _ rfl
        (listMapOpt_symSlot_cons _ _ _ _ rfl
        (listMapOpt_symSlot_cons _ _ _ _ rfl
        (listMapOpt_symSlot_cons _ _ _ _ rfl rfl))))))))))))
    refine symExecTreeV2WithTrees_wpUntilOkV2 (p := p3) (body := Captured.body_3)
      (q := ⟨args1, cm⟩) (base := base) (cuts := SymCutConfigV2.empty) (stop := fun _ => False)
      (post := fun o => o = .returned ⟨expected, cm⟩)
      (onCutBlock := fun _ _ _ => False) (onCutCall := fun _ _ _ _ _ _ => False)
      hValid.1 (memInCallerScope_entry cm)
      (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
      rfl rfl rfl hConcBb1 position_bb1_tree ?_
    refine ⟨symObsCheckEntry_sound hMatch1 hRefs1 position_bb1_obs_ok, base, expected, rfl, ?_, ?_, ?_, ?_⟩
    · rw [SymValV2.evalFrom_structVal,
          evalSymValsV2From_cons _ _ _ _ _ _ (by rw [SymValV2.evalFrom_arg]; rfl)
          (evalSymValsV2From_cons _ _ _ _ _ _ (by rw [SymValV2.evalFrom_arg]; rfl)
          (evalSymValsV2From_cons _ _ _ _ _ _ (by rw [SymValV2.evalFrom_projField, SymValV2.evalFrom_arg]; rfl)
          (evalSymValsV2From_cons _ _ _ _ _ _ (by rw [SymValV2.evalFrom_projField, SymValV2.evalFrom_arg]; rfl)
            (evalSymValsV2From_nil _ _))))]
    · change (refsValidInMem base (.ref .shared (.array tyU8 18)) (.ptr pRef) && (true && (true && (true && true)))) = true
      rw [hRefP]; rfl
    · have hSpEq : valueAccessSpans base Captured.ty_0 expected =
          valueAccessSpans base (.ref .shared (.array tyU8 18)) (.ptr pRef) := by
        unfold valueAccessSpans
        have hN1 : (!tyHasNestedHeapHandleV2 Captured.ty_0) = true := rfl
        have hN2 : (!tyHasNestedHeapHandleV2 (.ref .shared (.array tyU8 18))) = true := rfl
        rw [hN1, hN2, ite_bool_true rfl, ite_bool_true rfl]
        change refAccessSpans (.ref .shared (.array tyU8 18)) (.ptr pRef) ++ ([] ++ ([] ++ ([] ++ []))) =
          refAccessSpans (.ref .shared (.array tyU8 18)) (.ptr pRef)
        rw [List.append_nil, List.append_nil, List.append_nil, List.append_nil]
      rw [hSpEq]; exact hSpP
    · rw [extractCallerMemory_entry cm hValid.1]
  have hWp : ∃ fuel, wpUntilOkV2 p3 (fun _ => False) (fun o => o = .returned ⟨expected, cm⟩) fuel
      (stateV2 (frameV2 3 0 0 (initLocalsLoop Captured.body_3 args0 0 Captured.body_3.locals)) cm base) := by
    let onCB : BasicBlockId → FrameState → MemoryState → Prop := fun _ fr ms =>
      fr = frameV2 3 0 5 lsCall ∧ ms = base
    refine symExecTreeV2WithTrees_wpUntilOkV2 (p := p3) (body := Captured.body_3)
      (q := ⟨args0, cm⟩) (base := base) (cuts := positionCallCuts) (stop := fun _ => False)
      (post := fun o => o = .returned ⟨expected, cm⟩) (onCutBlock := onCB)
      (onCutCall := fun _ _ _ _ _ _ => False)
      hValid.1 (memInCallerScope_entry cm)
      (fun _ _ _ ⟨hFr, hMs⟩ => by rw [hFr, hMs]; exact hPost)
      (fun _ _ _ _ _ _ h => False.elim h)
      rfl rfl (initSymFrameV2_locals_wf 3 Captured.body_3) hConc0 position_cut_tree ?_
    let ⟨hDef, hBlk, hSt, hMem⟩ := position_cut_meta
    refine ⟨symObsCheckValOnly_sound hMatch position_cut_obs_ok, base, frameV2 3 0 5 lsCall, ?_, ?_, rfl, rfl⟩
    · rw [hMem]; rfl
    · dsimp only [SymFrameV2.concretizeFrom]; rw [hConcCall, hDef, hBlk, hSt]
  have hRuns : RunsV2 p3 (fun o => o = .returned ⟨expected, cm⟩)
      (stateV2 (frameV2 3 0 0 (initLocalsLoop Captured.body_3 args0 0 Captured.body_3.locals)) cm base) :=
    wpUntilV2_to_runsV2 hWp (fun _ h => False.elim h)
  let ⟨_, hExec⟩ := execProgV2_of_runsV2 hInit hRuns
  let ⟨hWfRes, hBeh, hNdiv, hPostExec⟩ := spec_and_behaviorV2_of_exec_eq hExec
  exact ⟨hWfRes, hNdiv, hBeh, hPostExec (fun o => o = .returned ⟨expected, cm⟩) rfl⟩

/-! ## Top-Level Unit Verification Theorem -/

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro defId body hGet
    cases defId with
    | zero =>
      cases hGet
      exact bodyVerifiedV2_of_wf rfl rfl fun q hV =>
        let ⟨_, _, _, _, _, _, _, hWf, _⟩ := adrs_verified q hV; hWf
    | succ d1 =>
      cases d1 with
      | zero =>
        cases hGet
        exact bodyVerifiedV2_of_wf rfl rfl fun q hV =>
          let ⟨_, _, _, _, _, _, _, _, hWf, _⟩ := positionAdrs_verified q hV; hWf
      | succ d2 =>
        cases d2 with
        | zero =>
          cases hGet
          exact bodyVerifiedV2_of_wf rfl rfl fun q hV =>
            let ⟨_, _, _, hWf, _⟩ := pos_verified q hV; hWf
        | succ d3 =>
          cases d3 with
          | zero =>
            cases hGet
            exact bodyVerifiedV2_of_wf rfl rfl fun q hV =>
              let ⟨_, _, _, _, hWf, _⟩ := position_verified q hV; hWf
          | succ d4 => cases hGet
  · refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨0, Captured.body_0, rfl, rfl, fun q hV => ?_⟩
      let ⟨l, t, ty, k, w2, w3, hA, _, hRet⟩ := adrs_verified q hV
      exact ⟨l, t, ty, k, w2, w3, hA, hRet⟩
    · refine ⟨1, Captured.body_1, rfl, rfl, fun q hV => ?_⟩
      let ⟨pRef, l, t, lf, ty, w2, w3, hA, _, hRet⟩ := positionAdrs_verified q hV
      exact ⟨pRef, l, t, lf, ty, w2, w3, hA, hRet⟩
    · refine ⟨2, Captured.body_2, rfl, rfl, fun q hV => ?_⟩
      let ⟨idx, lay, hA, _, hRet⟩ := pos_verified q hV
      exact ⟨idx, lay, hA, hRet⟩
    · refine ⟨3, Captured.body_3, rfl, rfl, fun q hV => ?_⟩
      let ⟨pRef, idx, lay, hA, _, hRet⟩ := position_verified q hV
      exact ⟨pRef, idx, lay, hA, hRet⟩

end Proof

end
