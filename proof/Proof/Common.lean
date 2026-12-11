module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Lemmas
public import Init.Data.Nat.Bitwise.Basic
public import Init.Data.Nat.Bitwise.Lemmas
public import Init.Data.List.Basic
public import Init.Data.UInt.Basic
public import Init.Data.BitVec.Lemmas
public import Init.Omega
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Spec.Model
public import Anneal.InitLemmas
public import Anneal.MirWp
public import Anneal.MirSymExec.V2
public import Anneal.SccSharding.BinChunkTree
public import Anneal.LoopInvV2
public import Anneal.CallSummaryV2

@[expose] public section

/-!
# Shared Proof Infrastructure (`Proof.Common`)

Reusable lemmas across all `leansphincs` Anneal verification units:
1. Total-correctness adequacy wrappers (`symExecV2_exact_total`).
2. Scalar, bitwise, and byte-encoding lemmas bridging `Trusted.MirSemantics`
   evaluation to `Spec.Model`.
3. Reflection-checked `SymObligationV2` discharger (`symObsCheckValOnly` +
   `symObsCheckValOnly_sound`) so proofs never hand-list side obligations.
-/

namespace Proof.Common

open Trusted.MirAst Trusted.MirSemantics Spec.Model
open Anneal.InitLemmas Anneal.MirWp Anneal.MirSymExec.V2 Anneal.LoopInvV2 Anneal.CallSummaryV2

/-! ## 1. Common Types and Total-Correctness Adequacy -/

abbrev tyU8 : MirTy := .int .i8 false
abbrev tyU32 : MirTy := .int .i32 false
abbrev tyU64 : MirTy := .int .i64 false
abbrev tyUsize : MirTy := .int .isize false

theorem evalSymValsV2From_nil (args : List Val) (base : MemoryState) :
    evalSymValsV2From args base [] = some [] := rfl

theorem evalSymValsV2From_cons (args : List Val) (base : MemoryState)
    (hd : SymValV2) (tl : List SymValV2) (v : Val) (vs : List Val)
    (h1 : hd.evalFrom args base = some v)
    (h2 : evalSymValsV2From args base tl = some vs) :
    evalSymValsV2From args base (hd :: tl) = some (v :: vs) := by
  change (match hd.evalFrom args base with
    | none => none
    | some x => match evalSymValsV2From args base tl with
      | none => none | some xs => some (x :: xs)) = some (v :: vs)
  rw [h1, h2]

/-- Exact total-correctness adequacy from `symExecTreeV2` (no raw pointers in
parameters): yields `WellFormedV2` and `returnsExact`. -/
theorem symExecV2_exact_total {p : Program} {defId : DefId} {body : Body}
    {q : Query} {cuts : SymCutConfigV2} {fuel : Nat} {tree : SymTreeV2}
    {out : Out}
    {onCutBlock : BasicBlockId → FrameState → MemoryState → Prop}
    {onCutCall :
      DefId → List Val → LocalId → BasicBlockId → FrameState → MemoryState → Prop}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 p body = true)
    (hValid : ValidEntryArgsV2 body q)
    (hNoRaw : tyListHasRawPtrV2
      ((body.locals.drop 1).take body.argumentCount) = false)
    (hArgLen : ∀ k, k < body.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? q.args k = some v)
    (hExec : symExecTreeV2 body cuts fuel (initSymFrameV2 defId body) [] =
      .ok tree)
    (hCutBlock : ∀ bb fr memState, onCutBlock bb fr memState →
      RunsV2 (entryProgForBody p defId) (fun o => o = .returned out)
        (stateV2 fr q.callerMem memState))
    (hCutCall : ∀ callee argVals dst tgt fr memState,
      onCutCall callee argVals dst tgt fr memState →
      RunsV2 (entryProgForBody p defId) (fun o => o = .returned out)
        (stateV2 fr q.callerMem memState))
    (hHolds : SymTreeHoldsV2 (entryProgForBody p defId) q
      (fun o => o = .returned out) onCutBlock onCutCall tree) :
    WellFormedV2 (entryProgForBody p defId) q ∧
      returnsExact p defId q out := by
  let ctx : BodyCtx := ⟨p, defId, body⟩
  have hInit := ctx.initStateV2_ok_frameV2 hBody hAdm hValid hNoRaw
  have hConc := initSymFrameV2_concretize (defId := defId) (cm := q.callerMem) hArgLen
  have hWf := initSymFrameV2_locals_wf defId body
  have hBody' : Trusted.MirSemantics.getElem? (entryProgForBody p defId).bodies defId =
      some body := hBody
  have hRuns := symExecTreeV2_sound hValid.1 hCutBlock hCutCall hBody' rfl hWf
    hConc hExec hHolds
  let ⟨_, hExecProg⟩ := execProgV2_of_runsV2 hInit hRuns
  let ⟨hWfRes, hBeh, hNdiv, hPost⟩ := spec_and_behaviorV2_of_exec_eq hExecProg
  exact ⟨hWfRes, hNdiv, hBeh, hPost (fun o => o = .returned out) rfl⟩

/-- Extract the side-obligation list from a straight-line `.ret` symbolic tree. -/
noncomputable def getRetObs (body : Body) (defId fuel : Nat) : List SymObligationV2 :=
  match symExecTreeV2 body SymCutConfigV2.empty fuel (initSymFrameV2 defId body) [] with
  | .ok (.ret _ _ obs _) => obs
  | _ => []

/-! ## 2. Scalar, Bitwise, and Byte-Encoding Lemmas -/

theorem uint8_eq_of_toNat_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b := by
  cases a with
  | ofBitVec av =>
    cases b with
    | ofBitVec bv =>
      apply congrArg UInt8.ofBitVec
      exact bitVec_eq_of_toNat_eq h

theorem uint64_eq_of_toNat_eq {a b : UInt64} (h : a.toNat = b.toNat) : a = b := by
  cases a with
  | ofBitVec av =>
    cases b with
    | ofBitVec bv =>
      apply congrArg UInt64.ofBitVec
      exact bitVec_eq_of_toNat_eq h

theorem uint8_ofNat_toNat (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := rfl

theorem u8_ofNat_mod (n : Nat) : UInt8.ofNat (n % 256) = UInt8.ofNat n := by
  apply uint8_eq_of_toNat_eq
  rw [uint8_ofNat_toNat, uint8_ofNat_toNat]
  exact Nat.mod_eq_of_lt (Nat.mod_lt n (by decide))

theorem scalar_toNat_lt_of_wf {sv : ScalarVal} (hWf : sv.wf = true) :
    sv.bits.toNat < intWidthModulus sv.width := by
  unfold ScalarVal.wf at hWf
  have hEq : truncateBits sv.width sv.bits = sv.bits := beq_iff_eq.mp hWf
  rw [← hEq, toNat_truncateBits]
  exact Nat.mod_lt _ (intWidth_modulus_pos sv.width)

theorem checkValV2_uint_inv {v : Val} {w : IntWidth}
    (h : checkValV2 v (.int w false) = true) :
    ∃ bits : BitVec 128,
      v = .scalar ⟨w, false, bits⟩ ∧
      bits.toNat < intWidthModulus w ∧
      ScalarVal.wf ⟨w, false, bits⟩ = true := by
  let ⟨sv, hEq, hW, hS, hWf⟩ := checkValV2_int_inv h
  cases sv with
  | mk sw ss sb =>
    dsimp only at hW hS
    subst hW; subst hS
    exact ⟨sb, hEq, scalar_toNat_lt_of_wf hWf, hWf⟩

theorem checkValV2_scalar_of_wf (sv : ScalarVal) (hWf : sv.wf = true) :
    checkValV2 (.scalar sv) (.int sv.width sv.signed) = true := by
  change (match (if sv.wf then some (.int sv.width sv.signed) else none) with
    | some vTy => MirTy.beq vTy (.int sv.width sv.signed)
    | none => false) = true
  rw [hWf]
  exact MirTy.beq_iff.mpr rfl

theorem checkValV2_unsigned_of_lt {w : IntWidth} {n : Nat}
    (hLt : n < intWidthModulus w) :
    checkValV2 (.scalar ⟨w, false, BitVec.ofNat 128 n⟩) (.int w false) = true := by
  have h128 : n < Nat.pow 2 128 := Nat.lt_of_lt_of_le hLt (intWidthModulus_le_pow_128 w)
  have hTrunc : truncateBits w (BitVec.ofNat 128 n) = BitVec.ofNat 128 n := by
    apply truncateBits_of_toNat_lt
    rw [bv_toNat_ofNat_of_lt h128]
    exact hLt
  apply checkValV2_scalar_of_wf
  dsimp only [ScalarVal.wf]
  rw [hTrunc]
  exact beq_self_eq_true _

theorem checkValV2_byteVal (b : UInt8) :
    checkValV2 (byteVal b) tyU8 = true :=
  checkValV2_byte_scalar b

theorem checkValV2_usizeVal {n : Nat} (hLt : n < Nat.pow 2 64) :
    checkValV2 (usizeVal n) tyUsize = true :=
  checkValV2_unsigned_of_lt (w := .isize) hLt

theorem checkValV2_u64Val (w : UInt64) :
    checkValV2 (u64Val w) tyU64 = true :=
  checkValV2_unsigned_of_lt (w := .i64) w.toBitVec.isLt

theorem checkValV2_scalar_truncate (w : IntWidth) (s : Bool) (x : BitVec 128) :
    checkValV2 (.scalar ⟨w, s, truncateBits w x⟩) (.int w s) = true :=
  checkValV2_scalar_of_wf ⟨w, s, truncateBits w x⟩ (scalarWf_truncateBits w s x)

theorem checkValV2_array_eq (vs : List Val) (elemTy : MirTy) (len : Nat) :
    checkValV2 (.array vs) (.array elemTy len) =
      (Nat.beq vs.length len && checkValUniformV2 (fun v => checkValV2 v elemTy) vs) := rfl

theorem checkValV2_tuple_eq (vs : List Val) (ts : List MirTy) :
    checkValV2 (.tuple vs) (.tuple ts) = checkValV2List vs ts := rfl

theorem checkValV2_struct_eq (vs : List Val) (lay : StructLayout) (fs : List MirTy) :
    checkValV2 (.tuple vs) (.struct_ lay fs) = checkValV2List vs fs := rfl

theorem checkValV2_tuple_inv {v : Val} {ts : List MirTy}
    (h : checkValV2 v (.tuple ts) = true) :
    ∃ vs, v = .tuple vs ∧ checkValV2List vs ts = true := by
  cases v with
  | tuple vs => exact ⟨vs, rfl, h⟩
  | boxPtr _ len => cases len <;> cases h
  | optionVal o => cases o <;> cases h
  | _ => cases h

theorem checkValV2_struct_inv {v : Val} {lay : StructLayout} {fs : List MirTy}
    (h : checkValV2 v (.struct_ lay fs) = true) :
    ∃ vs, v = .tuple vs ∧ checkValV2List vs fs = true := by
  cases v with
  | tuple vs => exact ⟨vs, rfl, h⟩
  | boxPtr _ len => cases len <;> cases h
  | optionVal o => cases o <;> cases h
  | _ => cases h

theorem checkValV2_array_inv {v : Val} {elemTy : MirTy} {len : Nat}
    (h : checkValV2 v (.array elemTy len) = true) :
    ∃ vs, v = .array vs ∧ vs.length = len ∧
      checkValUniformV2 (fun x => checkValV2 x elemTy) vs = true := by
  cases v with
  | array vs =>
    rw [checkValV2_array_eq] at h
    have hP := (Bool.and_eq_true _ _).mp h
    exact ⟨vs, rfl, Nat.eq_of_beq_eq_true hP.1, hP.2⟩
  | boxPtr _ l => cases l <;> cases h
  | optionVal o => cases o <;> cases h
  | _ => cases h

theorem checkValV2_ref_array_inv {v : Val} {rm : Mutability} {elemTy : MirTy} {len : Nat}
    (h : checkValV2 v (.ref rm (.array elemTy len)) = true) :
    ∃ p, v = .ptr p ∧ IntWidth.beq p.width .isize = true := by
  cases v with
  | ptr p => exact ⟨p, rfl, h⟩
  | boxPtr _ l => cases l <;> cases h
  | optionVal o => cases o <;> cases h
  | _ => cases h

theorem checkValV2_ref_struct_inv {v : Val} {rm : Mutability} {lay : StructLayout} {fs : List MirTy}
    (h : checkValV2 v (.ref rm (.struct_ lay fs)) = true) :
    ∃ p, v = .ptr p ∧ IntWidth.beq p.width .isize = true := by
  cases v with
  | ptr p => exact ⟨p, rfl, h⟩
  | boxPtr _ l => cases l <;> cases h
  | optionVal o => cases o <;> cases h
  | _ => cases h

theorem checkValV2_ref_slice_inv {v : Val} {rm : Mutability} {elemTy : MirTy}
    (h : checkValV2 v (.ref rm (.slice elemTy)) = true) :
    ∃ p len, v = .slicePtr p len ∧ IntWidth.beq p.width .isize = true := by
  cases v with
  | slicePtr p len => exact ⟨p, len, rfl, h⟩
  | boxPtr _ l => cases l <;> cases h
  | optionVal o => cases o <;> cases h
  | _ => cases h

theorem checkValV2List_eq_checkArgsMatchV2 :
    ∀ (vs : List Val) (ts : List MirTy), checkValV2List vs ts = checkArgsMatchV2 vs ts
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | v :: vs, t :: ts => by
    change (checkValV2 v t && checkValV2List vs ts) = (checkValV2 v t && checkArgsMatchV2 vs ts)
    rw [checkValV2List_eq_checkArgsMatchV2 vs ts]

theorem checkValUniformV2_bytes (bs : List UInt8) :
    checkValUniformV2 (fun v => checkValV2 v tyU8) (bs.map byteVal) = true := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    change (checkValV2 (byteVal b) tyU8 && checkValUniformV2 (fun v => checkValV2 v tyU8) (rest.map byteVal)) = true
    rw [checkValV2_byteVal b, ih]; rfl

theorem checkValV2_bytesVal (bs : List UInt8) :
    checkValV2 (bytesVal bs) (.array tyU8 bs.length) = true := by
  rw [bytesVal, checkValV2_array_eq]
  rw [list_length_map, Nat.beq_refl, checkValUniformV2_bytes]; rfl

theorem refsValidInMem_bytesVal (m : MemoryState) (bs : List UInt8) :
    refsValidInMem m (.array tyU8 bs.length) (bytesVal bs) = true := by
  unfold refsValidInMem
  dsimp only [bytesVal]
  induction bs with
  | nil => rfl
  | cons _ rest ih => exact ih

theorem valueAccessSpans_bytesVal (m : MemoryState) (bs : List UInt8) :
    valueAccessSpans m (.array tyU8 bs.length) (bytesVal bs) = [] := by
  unfold valueAccessSpans
  dsimp only [bytesVal]
  induction bs with
  | nil => rfl
  | cons _ rest ih => exact ih

theorem be1_eq (n : Nat) : be 1 n = [UInt8.ofNat (n % 256)] := by
  dsimp only [be, List.range, List.range.loop, List.reverse, List.reverseAux, List.map]
  have h0 : Nat.pow 256 0 = 1 := rfl
  rw [h0, Nat.div_one, u8_ofNat_mod]

theorem div_256_iter (n : Nat) :
    n / 256 / 256 = n / 65536 ∧
    n / 256 / 256 / 256 = n / 16777216 ∧
    n / 256 / 256 / 256 / 256 = n / 4294967296 ∧
    n / 256 / 256 / 256 / 256 / 256 = n / 1099511627776 ∧
    n / 256 / 256 / 256 / 256 / 256 / 256 = n / 281474976710656 ∧
    n / 256 / 256 / 256 / 256 / 256 / 256 / 256 = n / 72057594037927936 := by
  have h2 : n / 256 / 256 = n / 65536 := Nat.div_div_eq_div_mul n 256 256
  have h3 : n / 256 / 256 / 256 = n / 16777216 := by rw [h2]; exact Nat.div_div_eq_div_mul n 65536 256
  have h4 : n / 256 / 256 / 256 / 256 = n / 4294967296 := by rw [h3]; exact Nat.div_div_eq_div_mul n 16777216 256
  have h5 : n / 256 / 256 / 256 / 256 / 256 = n / 1099511627776 := by rw [h4]; exact Nat.div_div_eq_div_mul n 4294967296 256
  have h6 : n / 256 / 256 / 256 / 256 / 256 / 256 = n / 281474976710656 := by rw [h5]; exact Nat.div_div_eq_div_mul n 1099511627776 256
  have h7 : n / 256 / 256 / 256 / 256 / 256 / 256 / 256 = n / 72057594037927936 := by rw [h6]; exact Nat.div_div_eq_div_mul n 281474976710656 256
  exact ⟨h2, h3, h4, h5, h6, h7⟩

theorem be4_eq (n : Nat) : be 4 n = encodeUInt .big 4 n := by
  dsimp only [be, encodeUInt, leBytesOfNat, List.range, List.range.loop,
              List.reverse, List.reverseAux, List.map]
  have ⟨h2, h3, _, _, _, _⟩ := div_256_iter n
  have hp0 : Nat.pow 256 0 = 1 := rfl
  have hp1 : Nat.pow 256 1 = 256 := rfl
  have hp2 : Nat.pow 256 2 = 65536 := rfl
  have hp3 : Nat.pow 256 3 = 16777216 := rfl
  rw [hp0, hp1, hp2, hp3, Nat.div_one]
  change [UInt8.ofNat (n / 16777216), UInt8.ofNat (n / 65536), UInt8.ofNat (n / 256), UInt8.ofNat n] =
    [UInt8.ofNat ((n / 256 / 256 / 256) % 256), UInt8.ofNat ((n / 256 / 256) % 256),
     UInt8.ofNat ((n / 256) % 256), UInt8.ofNat (n % 256)]
  rw [h3, h2, u8_ofNat_mod, u8_ofNat_mod, u8_ofNat_mod, u8_ofNat_mod]

theorem be8_eq (n : Nat) : be 8 n = encodeUInt .big 8 n := by
  dsimp only [be, encodeUInt, leBytesOfNat, List.range, List.range.loop,
              List.reverse, List.reverseAux, List.map]
  have ⟨h2, h3, h4, h5, h6, h7⟩ := div_256_iter n
  have hp0 : Nat.pow 256 0 = 1 := rfl
  have hp1 : Nat.pow 256 1 = 256 := rfl
  have hp2 : Nat.pow 256 2 = 65536 := rfl
  have hp3 : Nat.pow 256 3 = 16777216 := rfl
  have hp4 : Nat.pow 256 4 = 4294967296 := rfl
  have hp5 : Nat.pow 256 5 = 1099511627776 := rfl
  have hp6 : Nat.pow 256 6 = 281474976710656 := rfl
  have hp7 : Nat.pow 256 7 = 72057594037927936 := rfl
  rw [hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, Nat.div_one]
  change [UInt8.ofNat (n / 72057594037927936), UInt8.ofNat (n / 281474976710656),
          UInt8.ofNat (n / 1099511627776), UInt8.ofNat (n / 4294967296),
          UInt8.ofNat (n / 16777216), UInt8.ofNat (n / 65536),
          UInt8.ofNat (n / 256), UInt8.ofNat n] =
    [UInt8.ofNat ((n / 256 / 256 / 256 / 256 / 256 / 256 / 256) % 256),
     UInt8.ofNat ((n / 256 / 256 / 256 / 256 / 256 / 256) % 256),
     UInt8.ofNat ((n / 256 / 256 / 256 / 256 / 256) % 256),
     UInt8.ofNat ((n / 256 / 256 / 256 / 256) % 256),
     UInt8.ofNat ((n / 256 / 256 / 256) % 256),
     UInt8.ofNat ((n / 256 / 256) % 256),
     UInt8.ofNat ((n / 256) % 256),
     UInt8.ofNat (n % 256)]
  rw [h7, h6, h5, h4, h3, h2,
      u8_ofNat_mod, u8_ofNat_mod, u8_ofNat_mod, u8_ofNat_mod,
      u8_ofNat_mod, u8_ofNat_mod, u8_ofNat_mod, u8_ofNat_mod]

private theorem u8_mod_div_eq (n b q : Nat) (hb : 0 < b) :
    UInt8.ofNat ((n % (b * (256 * q))) / b) = UInt8.ofNat (n / b) := by
  apply uint8_eq_of_toNat_eq
  rw [uint8_ofNat_toNat, uint8_ofNat_toNat]
  have hEq : n = (b * (256 * q)) * (n / (b * (256 * q))) + n % (b * (256 * q)) :=
    (Nat.div_add_mod _ _).symm
  have hStep : n / b =
      (n % (b * (256 * q))) / b + 256 * (q * (n / (b * (256 * q)))) := by
    conv => lhs; rw [hEq]
    have hRearr : b * (256 * q) * (n / (b * (256 * q))) =
        b * (256 * (q * (n / (b * (256 * q))))) := by
      rw [Nat.mul_assoc, Nat.mul_assoc]
    rw [hRearr, Nat.add_comm, Nat.add_mul_div_left _ _ hb]
  rw [hStep, Nat.add_mul_mod_self_left]

theorem be4_mod_u32 (n : Nat) :
    encodeUInt .big 4 (n % Nat.pow 2 32) = be 4 n := by
  rw [← be4_eq]
  dsimp only [be, List.range, List.range.loop, List.reverse, List.reverseAux, List.map]
  change [UInt8.ofNat ((n % (16777216 * (256 * 1))) / 16777216),
          UInt8.ofNat ((n % (65536 * (256 * 256))) / 65536),
          UInt8.ofNat ((n % (256 * (256 * 65536))) / 256),
          UInt8.ofNat ((n % (1 * (256 * 16777216))) / 1)] =
         [UInt8.ofNat (n / 16777216), UInt8.ofNat (n / 65536),
          UInt8.ofNat (n / 256), UInt8.ofNat (n / 1)]
  rw [u8_mod_div_eq n 16777216 1 (by decide),
      u8_mod_div_eq n 65536 256 (by decide),
      u8_mod_div_eq n 256 65536 (by decide),
      u8_mod_div_eq n 1 16777216 (by decide)]

theorem be8_mod_u64 (n : Nat) :
    encodeUInt .big 8 (n % Nat.pow 2 64) = be 8 n := by
  rw [← be8_eq]
  dsimp only [be, List.range, List.range.loop, List.reverse, List.reverseAux, List.map]
  change [UInt8.ofNat ((n % (72057594037927936 * (256 * 1))) / 72057594037927936),
          UInt8.ofNat ((n % (281474976710656 * (256 * 256))) / 281474976710656),
          UInt8.ofNat ((n % (1099511627776 * (256 * 65536))) / 1099511627776),
          UInt8.ofNat ((n % (4294967296 * (256 * 16777216))) / 4294967296),
          UInt8.ofNat ((n % (16777216 * (256 * 4294967296))) / 16777216),
          UInt8.ofNat ((n % (65536 * (256 * 1099511627776))) / 65536),
          UInt8.ofNat ((n % (256 * (256 * 281474976710656))) / 256),
          UInt8.ofNat ((n % (1 * (256 * 72057594037927936))) / 1)] =
         [UInt8.ofNat (n / 72057594037927936), UInt8.ofNat (n / 281474976710656),
          UInt8.ofNat (n / 1099511627776), UInt8.ofNat (n / 4294967296),
          UInt8.ofNat (n / 16777216), UInt8.ofNat (n / 65536),
          UInt8.ofNat (n / 256), UInt8.ofNat (n / 1)]
  rw [u8_mod_div_eq n 72057594037927936 1 (by decide),
      u8_mod_div_eq n 281474976710656 256 (by decide),
      u8_mod_div_eq n 1099511627776 65536 (by decide),
      u8_mod_div_eq n 4294967296 16777216 (by decide),
      u8_mod_div_eq n 16777216 4294967296 (by decide),
      u8_mod_div_eq n 65536 1099511627776 (by decide),
      u8_mod_div_eq n 256 281474976710656 (by decide),
      u8_mod_div_eq n 1 72057594037927936 (by decide)]

theorem checkArgsMatchV2_getElem {args : List Val} {argTys : List MirTy} {k : Nat} {ty : MirTy}
    (hMatch : checkArgsMatchV2 args argTys = true)
    (hTy : Trusted.MirSemantics.getElem? argTys k = some ty) :
    ∃ v, Trusted.MirSemantics.getElem? args k = some v ∧ checkValV2 v ty = true := by
  induction args generalizing argTys k with
  | nil =>
    cases argTys with
    | nil => cases hTy
    | cons _ _ => cases hMatch
  | cons a rest ih =>
    cases argTys with
    | nil => cases hMatch
    | cons t ts =>
      have hBoth := (Bool.and_eq_true _ _).mp hMatch
      cases k with
      | zero =>
        cases hTy
        exact ⟨a, rfl, hBoth.1⟩
      | succ k' =>
        exact ih hBoth.2 hTy

/-! ## 2b. Array/Struct Value Decoding & Entry-Reference Load Bridges -/

theorem u8_toNat_lt (b : UInt8) : b.toNat < 256 := b.toBitVec.isLt

theorem u64_toNat_lt (w : UInt64) : w.toNat < Nat.pow 2 64 := w.toBitVec.isLt

theorem extractBytes?_bytesVal : ∀ bs : List UInt8, extractBytes? (bytesVal bs) = some bs
  | [] => rfl
  | b :: rest => by
    have h1 : extractU8? (byteVal b) = some b := by
      dsimp only [extractU8?, byteVal]
      have h128 : b.toNat < Nat.pow 2 128 := Nat.lt_trans (u8_toNat_lt b) (by decide)
      rw [bv_toNat_ofNat_of_lt h128]
      exact congrArg some (uint8_eq_of_toNat_eq (by rw [uint8_ofNat_toNat, Nat.mod_eq_of_lt (u8_toNat_lt b)]))
    have ih := extractBytes?_bytesVal rest
    dsimp only [extractBytes?, bytesVal] at ih ⊢
    dsimp only [List.map]
    unfold Spec.Model.listMapOpt
    rw [h1, ih]

theorem extractState?_stateVal : ∀ ws : List UInt64, extractState? (stateVal ws) = some ws
  | [] => rfl
  | w :: rest => by
    have h1 : extractU64? (u64Val w) = some w := by
      dsimp only [extractU64?, u64Val]
      have h128 : w.toNat < Nat.pow 2 128 := Nat.lt_trans (u64_toNat_lt w) (by decide)
      rw [bv_toNat_ofNat_of_lt h128]
      apply congrArg some
      apply uint64_eq_of_toNat_eq
      change w.toNat % Nat.pow 2 64 = w.toNat
      exact Nat.mod_eq_of_lt (u64_toNat_lt w)
    have ih := extractState?_stateVal rest
    dsimp only [extractState?, stateVal] at ih ⊢
    dsimp only [List.map]
    unfold Spec.Model.listMapOpt
    rw [h1, ih]

theorem checkValUniformV2_u64s (ws : List UInt64) :
    checkValUniformV2 (fun v => checkValV2 v tyU64) (ws.map u64Val) = true := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    change (checkValV2 (u64Val w) tyU64 && checkValUniformV2 (fun v => checkValV2 v tyU64) (rest.map u64Val)) = true
    rw [checkValV2_u64Val w, ih]; rfl

theorem checkValV2_stateVal (ws : List UInt64) :
    checkValV2 (stateVal ws) (.array tyU64 ws.length) = true := by
  rw [stateVal, checkValV2_array_eq, list_length_map, Nat.beq_refl, checkValUniformV2_u64s]; rfl

theorem refsValidInMem_stateVal (m : MemoryState) (ws : List UInt64) :
    refsValidInMem m (.array tyU64 ws.length) (stateVal ws) = true := by
  unfold refsValidInMem; dsimp only [stateVal]
  induction ws with | nil => rfl | cons _ _ ih => exact ih

theorem valueAccessSpans_stateVal (m : MemoryState) (ws : List UInt64) :
    valueAccessSpans m (.array tyU64 ws.length) (stateVal ws) = [] := by
  unfold valueAccessSpans; dsimp only [stateVal]
  induction ws with | nil => rfl | cons _ _ ih => exact ih

theorem checkValUniformV2_usizes : ∀ ns : List Nat,
    (∀ n, n ∈ ns → n < Nat.pow 2 64) →
    checkValUniformV2 (fun v => checkValV2 v tyUsize) (ns.map usizeVal) = true
  | [], _ => rfl
  | n :: rest, h => by
    change (checkValV2 (usizeVal n) tyUsize && checkValUniformV2 (fun v => checkValV2 v tyUsize) (rest.map usizeVal)) = true
    rw [checkValV2_usizeVal (h n (.head _)),
        checkValUniformV2_usizes rest (fun x hx => h x (.tail _ hx))]; rfl

theorem checkValV2_usizesVal {ns : List Nat} (h : ∀ n, n ∈ ns → n < Nat.pow 2 64) :
    checkValV2 (usizesVal ns) (.array tyUsize ns.length) = true := by
  rw [usizesVal, checkValV2_array_eq, list_length_map, Nat.beq_refl, checkValUniformV2_usizes ns h]; rfl

theorem refsValidInMem_usizesVal (m : MemoryState) (ns : List Nat) :
    refsValidInMem m (.array tyUsize ns.length) (usizesVal ns) = true := by
  unfold refsValidInMem; dsimp only [usizesVal]
  induction ns with | nil => rfl | cons _ _ ih => exact ih

theorem valueAccessSpans_usizesVal (m : MemoryState) (ns : List Nat) :
    valueAccessSpans m (.array tyUsize ns.length) (usizesVal ns) = [] := by
  unfold valueAccessSpans; dsimp only [usizesVal]
  induction ns with | nil => rfl | cons _ _ ih => exact ih

theorem refsValidInMemList_getElem {m : MemoryState} {argTys : List MirTy} {args : List Val}
    {k : Nat} {ty : MirTy}
    (hRefs : refsValidInMemList m argTys args = true)
    (hTy : Trusted.MirSemantics.getElem? argTys k = some ty) :
    ∃ v, Trusted.MirSemantics.getElem? args k = some v ∧ refsValidInMem m ty v = true := by
  induction argTys generalizing args k with
  | nil => cases hTy
  | cons t ts ih =>
    cases args with
    | nil => cases hRefs
    | cons a ar =>
      have hP := (Bool.and_eq_true _ _).mp hRefs
      cases k with
      | zero => cases hTy; exact ⟨a, rfl, hP.1⟩
      | succ k' => exact ih (args := ar) hP.2 hTy

theorem refValidInMem_of_refsValidInMem {m : MemoryState} {rm : Mutability} {pt : MirTy} {v : Val}
    (h : refsValidInMem m (.ref rm pt) v = true) :
    refValidInMem m rm pt v = .ok () := by
  unfold refsValidInMem at h
  cases hR : refValidInMem m rm pt v with
  | ok u => cases u; rfl
  | error k => rw [hR] at h; cases h

theorem decodeValV2_u8_inv {endian : TargetEndian} {bs : List AllocByte} {v : Val}
    (h : decodeValV2 endian tyU8 bs = .ok (some v)) :
    ∃ b : UInt8, v = byteVal b := by
  change decodeVal endian tyU8 bs = .ok (some v) at h
  unfold decodeVal at h
  dsimp only [tyU8, layoutOfTy, intLayout] at h
  cases hLen : Nat.beq bs.length 1 with
  | false => rw [hLen] at h; cases h
  | true =>
    rw [hLen] at h
    cases hInit : initBytes? bs with
    | none => rw [hInit] at h; cases h
    | some raw =>
      rw [hInit] at h
      dsimp only [evalConstLit] at h
      cases hTr : (truncateBits .i8 (BitVec.ofNat 128 (decodeUInt endian raw)) !=
          BitVec.ofNat 128 (decodeUInt endian raw)) with
      | true => rw [ite_bool_true hTr] at h; cases h
      | false =>
        rw [ite_bool_false hTr] at h; cases h
        let b := UInt8.ofNat (decodeUInt endian raw)
        refine ⟨b, ?_⟩
        dsimp only [byteVal]
        apply congrArg Val.scalar; apply congrArg (ScalarVal.mk .i8 false)
        apply bitVec_eq_of_toNat_eq
        have h128 : b.toNat < Nat.pow 2 128 := Nat.lt_trans (u8_toNat_lt b) (by decide)
        rw [bv_toNat_ofNat_of_lt h128, toNat_truncateBits]
        dsimp only [b]; rw [uint8_ofNat_toNat]
        have hMod : intWidthModulus .i8 = 256 := rfl
        rw [hMod]
        change (decodeUInt endian raw % Nat.pow 2 128) % 256 = decodeUInt endian raw % 256
        have hDiv : 256 ∣ Nat.pow 2 128 := ⟨Nat.pow 2 120, by decide⟩
        exact Nat.mod_mod_of_dvd _ hDiv

theorem decodeValV2_u64_inv {endian : TargetEndian} {bs : List AllocByte} {v : Val}
    (h : decodeValV2 endian tyU64 bs = .ok (some v)) :
    ∃ w : UInt64, v = u64Val w := by
  change decodeVal endian tyU64 bs = .ok (some v) at h
  unfold decodeVal at h
  dsimp only [tyU64, layoutOfTy, intLayout] at h
  cases hLen : Nat.beq bs.length 8 with
  | false => rw [hLen] at h; cases h
  | true =>
    rw [hLen] at h
    cases hInit : initBytes? bs with
    | none => rw [hInit] at h; cases h
    | some raw =>
      rw [hInit] at h
      dsimp only [evalConstLit] at h
      cases hTr : (truncateBits .i64 (BitVec.ofNat 128 (decodeUInt endian raw)) !=
          BitVec.ofNat 128 (decodeUInt endian raw)) with
      | true => rw [ite_bool_true hTr] at h; cases h
      | false =>
        rw [ite_bool_false hTr] at h; cases h
        let w := UInt64.ofNat (decodeUInt endian raw)
        refine ⟨w, ?_⟩
        dsimp only [u64Val]
        apply congrArg Val.scalar; apply congrArg (ScalarVal.mk .i64 false)
        apply bitVec_eq_of_toNat_eq
        have h128 : w.toNat < Nat.pow 2 128 := Nat.lt_trans (u64_toNat_lt w) (by decide)
        rw [bv_toNat_ofNat_of_lt h128, toNat_truncateBits]
        have hMod : intWidthModulus .i64 = Nat.pow 2 64 := rfl
        rw [hMod]
        change (decodeUInt endian raw % Nat.pow 2 128) % Nat.pow 2 64 =
          decodeUInt endian raw % Nat.pow 2 64
        have hDiv : Nat.pow 2 64 ∣ Nat.pow 2 128 := ⟨Nat.pow 2 64, by decide⟩
        exact Nat.mod_mod_of_dvd _ hDiv

theorem decodeFixedChunks_inv {elemSize : Nat}
    {f : List AllocByte → Except FaultKind (Option Val)}
    {α : Type} {g : α → Val}
    (hElem : ∀ bs v, f bs = .ok (some v) → ∃ x : α, v = g x) :
    ∀ {n : Nat} {bs : List AllocByte} {vs : List Val},
      decodeFixedChunks elemSize f n bs = .ok (some vs) →
      ∃ xs : List α, xs.length = n ∧ vs = xs.map g
  | 0, bs, vs, h => by
    unfold decodeFixedChunks at h
    cases hE : bs.isEmpty with
    | false => rw [hE] at h; cases h
    | true => rw [hE] at h; cases h; exact ⟨[], rfl, rfl⟩
  | k + 1, bs, vs, h => by
    unfold decodeFixedChunks at h
    cases h1 : f (bs.take elemSize) with
    | error _ => rw [h1] at h; cases h
    | ok ov =>
      rw [h1] at h
      cases h2 : decodeFixedChunks elemSize f k (bs.drop elemSize) with
      | error _ => rw [h2] at h; cases ov <;> cases h
      | ok ovs =>
        rw [h2] at h
        cases ov with
        | none => cases ovs <;> cases h
        | some v =>
          cases ovs with
          | none => cases h
          | some vr =>
            cases h
            let ⟨x, hx⟩ := hElem _ _ h1
            let ⟨xr, hLen, hMap⟩ := decodeFixedChunks_inv hElem h2
            exact ⟨x :: xr, congrArg Nat.succ hLen, by rw [hx, hMap]; rfl⟩

theorem decodeValV2_byteArray_inv {endian : TargetEndian} {len : Nat}
    {bs : List AllocByte} {v : Val}
    (h : decodeValV2 endian (.array tyU8 len) bs = .ok (some v)) :
    ∃ raw : List UInt8, raw.length = len ∧ v = bytesVal raw := by
  unfold decodeValV2 at h
  have hL : layoutOfTyV2 tyU8 = some ⟨1, 0⟩ := rfl
  rw [hL] at h; dsimp only at h
  cases hEq : Nat.beq bs.length (len * 1) with
  | false => rw [hEq] at h; cases h
  | true =>
    rw [hEq, Bool.not_true, ite_bool_false rfl] at h
    cases hCh : decodeFixedChunks 1 (decodeValV2 endian tyU8) len bs with
    | error _ => rw [hCh] at h; cases h
    | ok ovs =>
      rw [hCh] at h
      cases ovs with
      | none => cases h
      | some vs =>
        cases h
        let ⟨raw, hLen, hMap⟩ := decodeFixedChunks_inv (g := byteVal) (fun _ _ => decodeValV2_u8_inv) hCh
        exact ⟨raw, hLen, by rw [hMap]; rfl⟩

theorem decodeValV2_u64Array_inv {endian : TargetEndian} {len : Nat}
    {bs : List AllocByte} {v : Val}
    (h : decodeValV2 endian (.array tyU64 len) bs = .ok (some v)) :
    ∃ ws : List UInt64, ws.length = len ∧ v = stateVal ws := by
  unfold decodeValV2 at h
  have hL : layoutOfTyV2 tyU64 = some ⟨8, 3⟩ := rfl
  rw [hL] at h; dsimp only at h
  cases hEq : Nat.beq bs.length (len * 8) with
  | false => rw [hEq] at h; cases h
  | true =>
    rw [hEq, Bool.not_true, ite_bool_false rfl] at h
    cases hCh : decodeFixedChunks 8 (decodeValV2 endian tyU64) len bs with
    | error _ => rw [hCh] at h; cases h
    | ok ovs =>
      rw [hCh] at h
      cases ovs with
      | none => cases h
      | some vs =>
        cases h
        let ⟨ws, hLen, hMap⟩ := decodeFixedChunks_inv (g := u64Val) (fun _ _ => decodeValV2_u64_inv) hCh
        exact ⟨ws, hLen, by rw [hMap]; rfl⟩

theorem decodeValV2_vkStruct_inv {endian : TargetEndian} {lay : StructLayout}
    {bs : List AllocByte} {v : Val}
    (h : decodeValV2 endian (.struct_ lay [.array tyU8 18, .array tyU8 18]) bs = .ok (some v)) :
    ∃ pubSeed root : List UInt8, pubSeed.length = 18 ∧ root.length = 18 ∧
      v = .tuple [bytesVal pubSeed, bytesVal root] := by
  unfold decodeValV2 at h
  cases hL : layoutOfTyV2 (.struct_ lay [.array tyU8 18, .array tyU8 18]) with
  | none => rw [hL] at h; cases h
  | some ld =>
    rw [hL] at h; dsimp only at h
    cases hEq : Nat.beq bs.length ld.size with
    | false => rw [hEq] at h; cases h
    | true =>
      rw [hEq, Bool.not_true, ite_bool_false rfl] at h
      cases hFs : decodeStructFieldsV2 endian bs lay.fieldOffsets [.array tyU8 18, .array tyU8 18] with
      | error _ => rw [hFs] at h; cases h
      | ok ovs =>
        rw [hFs] at h
        cases ovs with
        | none => cases h
        | some vs =>
          cases h
          cases hOff : lay.fieldOffsets with
          | nil => rw [hOff] at hFs; cases hFs
          | cons o0 r1 =>
            cases r1 with
            | nil =>
              rw [hOff] at hFs; unfold decodeStructFieldsV2 at hFs
              have hA18 : layoutOfTyV2 (.array tyU8 18) = some ⟨18, 0⟩ := rfl
              rw [hA18] at hFs; dsimp only at hFs
              cases hD0 : decodeValV2 endian (.array tyU8 18) ((bs.drop o0).take 18) with
              | error _ => rw [hD0] at hFs; cases hFs
              | ok ov0 => rw [hD0] at hFs; cases ov0 <;> cases hFs
            | cons o1 r2 =>
              cases r2 with
              | cons o2 r3 =>
                rw [hOff] at hFs; unfold decodeStructFieldsV2 at hFs
                have hA18 : layoutOfTyV2 (.array tyU8 18) = some ⟨18, 0⟩ := rfl
                rw [hA18] at hFs; dsimp only at hFs
                cases hD0 : decodeValV2 endian (.array tyU8 18) ((bs.drop o0).take 18) with
                | error _ => rw [hD0] at hFs; cases hFs
                | ok ov0 =>
                  rw [hD0] at hFs
                  unfold decodeStructFieldsV2 at hFs
                  rw [hA18] at hFs; dsimp only at hFs
                  cases hD1 : decodeValV2 endian (.array tyU8 18) ((bs.drop o1).take 18) with
                  | error _ => rw [hD1] at hFs; cases ov0 <;> cases hFs
                  | ok ov1 => rw [hD1] at hFs; cases ov0 <;> cases ov1 <;> cases hFs
              | nil =>
                rw [hOff] at hFs
                unfold decodeStructFieldsV2 at hFs
                have hA18 : layoutOfTyV2 (.array tyU8 18) = some ⟨18, 0⟩ := rfl
                rw [hA18] at hFs; dsimp only at hFs
                cases hD0 : decodeValV2 endian (.array tyU8 18) ((bs.drop o0).take 18) with
                | error _ => rw [hD0] at hFs; cases hFs
                | ok ov0 =>
                  rw [hD0] at hFs
                  unfold decodeStructFieldsV2 at hFs
                  rw [hA18] at hFs; dsimp only at hFs
                  cases hD1 : decodeValV2 endian (.array tyU8 18) ((bs.drop o1).take 18) with
                  | error _ => rw [hD1] at hFs; cases ov0 <;> cases hFs
                  | ok ov1 =>
                    rw [hD1] at hFs
                    cases ov0 with
                    | none => cases ov1 <;> cases hFs
                    | some v0 =>
                      cases ov1 with
                      | none => cases hFs
                      | some v1 =>
                        cases hFs
                        let ⟨p, hLp, hVp⟩ := decodeValV2_byteArray_inv hD0
                        let ⟨r, hLr, hVr⟩ := decodeValV2_byteArray_inv hD1
                        exact ⟨p, r, hLp, hLr, by rw [hVp, hVr]⟩

/-- Pointee types supported for automatic reflection-checked entry deref loads. -/
noncomputable def isSimpleLoadPointee : MirTy → Bool
  | .array (.int .i8 false) len => Nat.blt 0 len
  | .array (.int .i64 false) len => Nat.blt 0 len
  | .struct_ lay [.array (.int .i8 false) n0, .array (.int .i8 false) n1] =>
    Nat.beq n0 18 && Nat.beq n1 18 && Nat.blt 0 lay.size
  | _ => false

theorem refValid_nonzero_sized_read {m : MemoryState} {rm : Mutability} {pt : MirTy} {pv : PtrVal}
    (hNotRef : isRefTy pt = false)
    (hNotUns : isUnsizedTy pt = false)
    (hNotStr : pt ≠ .str) (hNotFmt : pt ≠ .fmtFormatter)
    (hNotDyn : ∀ t, pt ≠ .dynTrait t) (hNotSlice : ∀ e, pt ≠ .slice e)
    (hPos : ∀ lay, layoutOfTyV2 pt = some lay → Nat.blt 0 lay.size = true)
    (hRef : refValidInMem m rm pt (.ptr pv) = .ok ()) :
    ∃ aid a lay decVal,
      layoutOfTyV2 pt = some lay ∧
      pv.allocId = some aid ∧
      findAllocation aid m.allocations = some a ∧
      a.live = true ∧
      isInBounds a pv.offsetBytes.toNat lay.size = true ∧
      isAligned a pv.offsetBytes.toNat lay.alignLog2 = true ∧
      (rm = .mut → a.mutability = .mut) ∧
      decodeValV2 profileV2TargetEndian pt ((a.bytes.drop pv.offsetBytes.toNat).take lay.size) = .ok (some decVal) ∧
      loadIndirectV2 m pt ⟨aid, pv.offsetBytes.toNat⟩ = .ok (some decVal) ∧
      readMemPtrV2 m pt pv = .ok decVal := by
  have hUnfold : refValidInMem m rm pt (.ptr pv) =
      if !isSupportedV2PointeeTy pt && !isOwnedDataTyV2 pt then .error .unsupported
      else match layoutOfTyV2 pt with
      | none => .error .unsupported
      | some lay =>
        match pv.allocId with
        | none =>
          if Nat.beq pv.offsetBytes.toNat 0 || Nat.blt 0 lay.size then .error .undefined
          else if !Nat.beq (Nat.mod pv.offsetBytes.toNat (Nat.pow 2 lay.alignLog2)) 0 then .error .undefined
          else match decodeValV2 profileV2TargetEndian pt [] with
            | .ok (some decVal) => ownedValidInMem m (Mutability.beq rm .mut) pt decVal
            | .ok none => .error .undefined
            | .error k => .error k
        | some aid =>
          match findAllocation aid m.allocations with
          | none => .error .undefined
          | some a =>
            if !a.live || !isInBounds a pv.offsetBytes.toNat lay.size ||
                !isAligned a pv.offsetBytes.toNat lay.alignLog2 then .error .undefined
            else if Mutability.beq rm .mut && Nat.blt 0 lay.size &&
                !Mutability.beq a.mutability .mut then .error .undefined
            else match decodeValV2 profileV2TargetEndian pt
                ((a.bytes.drop pv.offsetBytes.toNat).take lay.size) with
              | .ok (some decVal) => recOwnedValidFromV2 m (Mutability.beq rm .mut) [aid] pt decVal
              | .ok none => .error .undefined
              | .error k => .error k := by
    cases pt with
    | str => exact False.elim (hNotStr rfl)
    | fmtFormatter => exact False.elim (hNotFmt rfl)
    | dynTrait t => exact False.elim (hNotDyn t rfl)
    | slice e => exact False.elim (hNotSlice e rfl)
    | ref _ _ => cases hNotRef
    | _ => rfl
  rw [hUnfold] at hRef
  cases hSup : (!isSupportedV2PointeeTy pt && !isOwnedDataTyV2 pt) with
  | true => rw [ite_bool_true hSup] at hRef; cases hRef
  | false =>
    rw [ite_bool_false hSup] at hRef
    cases hLay : layoutOfTyV2 pt with
    | none => rw [hLay] at hRef; cases hRef
    | some lay =>
      rw [hLay] at hRef; dsimp only at hRef
      have hSizePos := hPos lay hLay
      cases hAid : pv.allocId with
      | none =>
        rw [hAid] at hRef; dsimp only at hRef
        have hBad : (Nat.beq pv.offsetBytes.toNat 0 || Nat.blt 0 lay.size) = true := by
          rw [hSizePos, Bool.or_true]
        rw [ite_bool_true hBad] at hRef; cases hRef
      | some aid =>
        rw [hAid] at hRef; dsimp only at hRef
        cases hFind : findAllocation aid m.allocations with
        | none => rw [hFind] at hRef; cases hRef
        | some a =>
          rw [hFind] at hRef; dsimp only at hRef
          cases hBad1 : (!a.live || !isInBounds a pv.offsetBytes.toNat lay.size ||
              !isAligned a pv.offsetBytes.toNat lay.alignLog2) with
          | true => rw [ite_bool_true hBad1] at hRef; cases hRef
          | false =>
            rw [ite_bool_false hBad1] at hRef
            have hB1 := bool_or_eq_false hBad1
            have hB2 := bool_or_eq_false hB1.1
            have hLive : a.live = true := by
              cases h : a.live with
              | true => rfl
              | false => rw [h] at hB2; cases hB2.1
            have hInB : isInBounds a pv.offsetBytes.toNat lay.size = true := by
              cases h : isInBounds a pv.offsetBytes.toNat lay.size with
              | true => rfl
              | false => rw [h] at hB2; cases hB2.2
            have hAl : isAligned a pv.offsetBytes.toNat lay.alignLog2 = true := by
              cases h : isAligned a pv.offsetBytes.toNat lay.alignLog2 with
              | true => rfl
              | false => rw [h] at hB1; cases hB1.2
            cases hBad2 : (Mutability.beq rm .mut && Nat.blt 0 lay.size && !Mutability.beq a.mutability .mut) with
            | true => rw [ite_bool_true hBad2] at hRef; cases hRef
            | false =>
              rw [ite_bool_false hBad2] at hRef
              have hMut : rm = .mut → a.mutability = .mut := by
                intro hRm; subst hRm
                cases hAm : a.mutability with
                | «mut» => rfl
                | shared => rw [hSizePos, hAm] at hBad2; cases hBad2
              cases hDec : decodeValV2 profileV2TargetEndian pt
                  ((a.bytes.drop pv.offsetBytes.toNat).take lay.size) with
              | error _ => rw [hDec] at hRef; cases hRef
              | ok ov =>
                rw [hDec] at hRef
                cases ov with
                | none => cases hRef
                | some decVal =>
                  have hNe0 : Nat.beq lay.size 0 = false := by
                    cases hZ : lay.size with
                    | zero => rw [hZ] at hSizePos; cases hSizePos
                    | succ _ => rfl
                  have hLoad : loadIndirectV2 m pt ⟨aid, pv.offsetBytes.toNat⟩ = .ok (some decVal) := by
                    unfold loadIndirectV2 readBytes
                    rw [hLay]; dsimp only
                    rw [hFind]; dsimp only
                    rw [ite_bool_false hNe0, ite_bool_false hBad1]; dsimp only
                    exact hDec
                  have hRead : readMemPtrV2 m pt pv = .ok decVal := by
                    unfold readMemPtrV2
                    rw [ite_bool_false hNotUns, hLay]; dsimp only
                    rw [hAid]; dsimp only
                    rw [hLoad]; dsimp only
                    rw [ite_bool_false hNotRef]
                  exact ⟨aid, a, lay, decVal, rfl, rfl, hFind, hLive, hInB, hAl, hMut, hDec, hLoad, hRead⟩

theorem refValid_byteArray_inv {cm : CallerMemory} {rm : Mutability} {len : Nat} {pv : PtrVal}
    (hPos : Nat.blt 0 len = true)
    (hRef : refsValidInMem (entryMemoryWithCaller cm) (.ref rm (.array tyU8 len)) (.ptr pv) = true) :
    ∃ (bs : List UInt8) (aid : AllocId) (a : Allocation),
      bs.length = len ∧
      pv.allocId = some aid ∧
      findAllocation aid cm.allocations = some a ∧
      a.live = true ∧
      isInBounds a pv.offsetBytes.toNat len = true ∧
      (rm = .mut → a.mutability = .mut) ∧
      readMemPtrV2 (entryMemoryWithCaller cm) (.array tyU8 len) pv = .ok (bytesVal bs) ∧
      readByteArray cm len pv = some bs := by
  have hOk := refValidInMem_of_refsValidInMem hRef
  have hLayEq : layoutOfTyV2 (.array tyU8 len) = some ⟨len * 1, 0⟩ := rfl
  have hSizePos : ∀ lay, layoutOfTyV2 (.array tyU8 len) = some lay → Nat.blt 0 lay.size = true := by
    intro lay hl; rw [hLayEq] at hl; cases hl; rw [Nat.mul_one]; exact hPos
  let ⟨aid, a, lay, decVal, hLay, hAid, hFind, hLive, hInB, _, hMut, hDec, hLoad, hRead⟩ :=
    refValid_nonzero_sized_read rfl rfl (by intro h; cases h) (by intro h; cases h)
      (by intro _ h; cases h) (by intro _ h; cases h) hSizePos hOk
  rw [hLayEq] at hLay; cases hLay
  rw [Nat.mul_one] at hInB
  let ⟨bs, hLen, hVal⟩ := decodeValV2_byteArray_inv hDec
  subst hVal
  refine ⟨bs, aid, a, hLen, hAid, hFind, hLive, hInB, hMut, hRead, ?_⟩
  unfold readByteArray loadPtr
  rw [hAid]; dsimp only
  rw [hLoad]; dsimp only
  exact extractBytes?_bytesVal bs

theorem refValid_u64Array_inv {cm : CallerMemory} {rm : Mutability} {len : Nat} {pv : PtrVal}
    (hPos : Nat.blt 0 len = true)
    (hRef : refsValidInMem (entryMemoryWithCaller cm) (.ref rm (.array tyU64 len)) (.ptr pv) = true) :
    ∃ (ws : List UInt64) (aid : AllocId) (a : Allocation),
      ws.length = len ∧
      pv.allocId = some aid ∧
      findAllocation aid cm.allocations = some a ∧
      a.live = true ∧
      isInBounds a pv.offsetBytes.toNat (len * 8) = true ∧
      isAligned a pv.offsetBytes.toNat 3 = true ∧
      (rm = .mut → a.mutability = .mut) ∧
      readMemPtrV2 (entryMemoryWithCaller cm) (.array tyU64 len) pv = .ok (stateVal ws) ∧
      (len = 25 → readState cm pv = some ws) := by
  have hOk := refValidInMem_of_refsValidInMem hRef
  have hLayEq : layoutOfTyV2 (.array tyU64 len) = some ⟨len * 8, 3⟩ := rfl
  have hSizePos : ∀ lay, layoutOfTyV2 (.array tyU64 len) = some lay → Nat.blt 0 lay.size = true := by
    intro lay hl; rw [hLayEq] at hl; cases hl
    cases len with | zero => cases hPos | succ k => rfl
  let ⟨aid, a, lay, decVal, hLay, hAid, hFind, hLive, hInB, hAl, hMut, hDec, hLoad, hRead⟩ :=
    refValid_nonzero_sized_read rfl rfl (by intro h; cases h) (by intro h; cases h)
      (by intro _ h; cases h) (by intro _ h; cases h) hSizePos hOk
  rw [hLayEq] at hLay; cases hLay
  let ⟨ws, hLen, hVal⟩ := decodeValV2_u64Array_inv hDec
  subst hVal
  refine ⟨ws, aid, a, hLen, hAid, hFind, hLive, hInB, hAl, hMut, hRead, ?_⟩
  intro h25; subst h25
  unfold readState loadPtr
  rw [hAid]; dsimp only
  rw [hLoad]; dsimp only
  exact extractState?_stateVal ws

theorem refValid_vkStruct_inv {cm : CallerMemory} {rm : Mutability} {lay : StructLayout} {pv : PtrVal}
    (hPos : Nat.blt 0 lay.size = true)
    (hRef : refsValidInMem (entryMemoryWithCaller cm)
      (.ref rm (.struct_ lay [.array tyU8 18, .array tyU8 18])) (.ptr pv) = true) :
    ∃ pubSeed root : List UInt8,
      pubSeed.length = 18 ∧ root.length = 18 ∧
      readMemPtrV2 (entryMemoryWithCaller cm)
        (.struct_ lay [.array tyU8 18, .array tyU8 18]) pv =
          .ok (.tuple [bytesVal pubSeed, bytesVal root]) ∧
      loadPtr cm (.struct_ lay [.array tyU8 18, .array tyU8 18]) pv =
          some (.tuple [bytesVal pubSeed, bytesVal root]) := by
  have hOk := refValidInMem_of_refsValidInMem hRef
  have hSizePos : ∀ ld, layoutOfTyV2 (.struct_ lay [.array tyU8 18, .array tyU8 18]) = some ld →
      Nat.blt 0 ld.size = true := by
    intro ld hl
    change layoutOfArrayV2 (.struct_ lay [.array tyU8 18, .array tyU8 18]) = some ld at hl
    unfold layoutOfArrayV2 at hl
    split at hl
    · cases hl
    · split at hl
      · cases hl; exact hPos
      · cases hl
  let ⟨aid, a, ld, decVal, hLay, hAid, hFind, _, _, _, _, hDec, hLoad, hRead⟩ :=
    refValid_nonzero_sized_read rfl rfl (by intro h; cases h) (by intro h; cases h)
      (by intro _ h; cases h) (by intro _ h; cases h) hSizePos hOk
  let ⟨pubSeed, root, hLp, hLr, hVal⟩ := decodeValV2_vkStruct_inv hDec
  subst hVal
  refine ⟨pubSeed, root, hLp, hLr, hRead, ?_⟩
  unfold loadPtr
  rw [hAid]; dsimp only
  rw [hLoad]

theorem refValid_simplePointee_read {m : MemoryState} {rm : Mutability} {pt : MirTy} {pv : PtrVal}
    (hSimple : isSimpleLoadPointee pt = true)
    (hRef : refsValidInMem m (.ref rm pt) (.ptr pv) = true) :
    ∃ v, readMemPtrV2 m pt pv = .ok v ∧ checkValV2 v pt = true := by
  have hOk := refValidInMem_of_refsValidInMem hRef
  unfold isSimpleLoadPointee at hSimple
  split at hSimple
  · rename_i len
    have hLayEq : layoutOfTyV2 (.array tyU8 len) = some ⟨len * 1, 0⟩ := rfl
    have hSizePos : ∀ lay, layoutOfTyV2 (.array tyU8 len) = some lay → Nat.blt 0 lay.size = true := by
      intro lay hl; rw [hLayEq] at hl; cases hl; rw [Nat.mul_one]; exact hSimple
    let ⟨_, _, _, decVal, _, _, _, _, _, _, _, hDec, _, hRead⟩ :=
      refValid_nonzero_sized_read rfl rfl (by intro h; cases h) (by intro h; cases h)
        (by intro _ h; cases h) (by intro _ h; cases h) hSizePos hOk
    let ⟨bs, hLen, hVal⟩ := decodeValV2_byteArray_inv hDec
    subst hVal
    have hChk := checkValV2_bytesVal bs; rw [hLen] at hChk
    exact ⟨bytesVal bs, hRead, hChk⟩
  · rename_i len
    have hLayEq : layoutOfTyV2 (.array tyU64 len) = some ⟨len * 8, 3⟩ := rfl
    have hSizePos : ∀ lay, layoutOfTyV2 (.array tyU64 len) = some lay → Nat.blt 0 lay.size = true := by
      intro lay hl; rw [hLayEq] at hl; cases hl
      cases len with | zero => cases hSimple | succ _ => rfl
    let ⟨_, _, _, decVal, _, _, _, _, _, _, _, hDec, _, hRead⟩ :=
      refValid_nonzero_sized_read rfl rfl (by intro h; cases h) (by intro h; cases h)
        (by intro _ h; cases h) (by intro _ h; cases h) hSizePos hOk
    let ⟨ws, hLen, hVal⟩ := decodeValV2_u64Array_inv hDec
    subst hVal
    have hChk := checkValV2_stateVal ws; rw [hLen] at hChk
    exact ⟨stateVal ws, hRead, hChk⟩
  · rename_i lay n0 n1
    have hP2 := (Bool.and_eq_true _ _).mp hSimple
    have hP1 := (Bool.and_eq_true _ _).mp hP2.1
    have hN0 : n0 = 18 := Nat.eq_of_beq_eq_true hP1.1
    have hN1 : n1 = 18 := Nat.eq_of_beq_eq_true hP1.2
    subst hN0; subst hN1
    have hSizePos : ∀ ld, layoutOfTyV2 (.struct_ lay [.array tyU8 18, .array tyU8 18]) = some ld →
        Nat.blt 0 ld.size = true := by
      intro ld hl
      change layoutOfArrayV2 (.struct_ lay [.array tyU8 18, .array tyU8 18]) = some ld at hl
      unfold layoutOfArrayV2 at hl
      split at hl
      · cases hl
      · split at hl
        · cases hl; exact hP2.2
        · cases hl
    let ⟨_, _, _, decVal, _, _, _, _, _, _, _, hDec, _, hRead⟩ :=
      refValid_nonzero_sized_read rfl rfl (by intro h; cases h) (by intro h; cases h)
        (by intro _ h; cases h) (by intro _ h; cases h) hSizePos hOk
    let ⟨pubSeed, root, hLp, hLr, hVal⟩ := decodeValV2_vkStruct_inv hDec
    subst hVal
    refine ⟨.tuple [bytesVal pubSeed, bytesVal root], hRead, ?_⟩
    rw [checkValV2_struct_eq, checkValV2List_eq_checkArgsMatchV2]
    dsimp only [checkArgsMatchV2]
    have hCp := checkValV2_bytesVal pubSeed; rw [hLp] at hCp
    have hCr := checkValV2_bytesVal root; rw [hLr] at hCr
    rw [hCp, hCr]; rfl
  · cases hSimple

/-! ## 3. Reflection-Checked Obligation Discharger (`symObsCheckValOnly`) -/

noncomputable def symInferBinOp (op : BinOp) (rhs : SymValV2)
    (ihL ihR : Option MirTy) : Option MirTy :=
  match op with
  | .shl | .shr =>
    match ihL, rhs with
    | some (.int w false), .conc (.scalar rsv) =>
      if rsv.wf &&
          (if rsv.signed then Nat.blt rsv.bits.toNat (intWidthHalfModulus rsv.width)
           else Nat.blt rsv.bits.toNat (intWidthModulus rsv.width)) then
        some (.int w false)
      else none
    | _, _ => none
  | .bitAnd | .bitOr | .bitXor | .add | .sub | .mul =>
    match ihL, ihR with
    | some (.int w1 false), some (.int w2 false) =>
      if IntWidth.beq w1 w2 then some (.int w1 false) else none
    | _, _ => none
  | .eq | .ne | .lt | .le | .gt | .ge =>
    match ihL, ihR with
    | some (.int w1 false), some (.int w2 false) =>
      if IntWidth.beq w1 w2 then some .bool else none
    | _, _ => none
  | _ => none

/-- Pure structural type inference on `SymValV2` defined via `@SymValV2.rec`.
When `allowLoads = true`, also infers entry dereference loads `.load .entry (.arg k) pt`
for `isSimpleLoadPointee pt`. -/
noncomputable def symInferTyAux (allowLoads : Bool) (argTys : List MirTy) : SymValV2 → Option MirTy :=
  @SymValV2.rec
    (fun _ => Unit) (fun _ => Option MirTy) (fun _ => Option (List MirTy))
    () (fun _ _ _ _ _ _ _ => ())
    (fun k => Trusted.MirSemantics.getElem? argTys k)
    (fun v =>
      match v with
      | .scalar sv => if sv.wf then some (.int sv.width sv.signed) else none
      | .bool _ => some .bool
      | .unit => some .unit
      | _ => none)
    (fun _ ih => match ih with | some .bool => some .bool | _ => none)
    (fun op _ ih =>
      match op, ih with
      | .not, some (.int w false) => some (.int w false)
      | _, _ => none)
    (fun op _ rhs ihL ihR => symInferBinOp op rhs ihL ihR)
    (fun castTy _ ih =>
      match castTy, ih with
      | .int wDst false, some (.int _ false) => some (.int wDst false)
      | _, _ => none)
    (fun idx _ ih =>
      match ih with
      | some (.struct_ _ fs) => Trusted.MirSemantics.getElem? fs idx
      | some (.tuple fs) => Trusted.MirSemantics.getElem? fs idx
      | _ => none)
    (fun len idx _ ih =>
      if Nat.blt idx len then
        match ih with
        | some (.array elemTy len') => if Nat.beq len' len then some elemTy else none
        | _ => none
      else none)
    (fun _ w s _ ih =>
      match s, ih with
      | false, some (.int w' false) =>
        if IntWidth.beq w' w then some (.array tyU8 w.byteSize) else none
      | _, _ => none)
    (fun _ w s _ ih =>
      match s, ih with
      | false, some (.array (.int .i8 false) len) =>
        if Nat.beq len w.byteSize then some (.int w false) else none
      | _, _ => none)
    (fun _ ihFs => match ihFs with | some ts => some (.tuple ts) | none => none)
    (fun st _ ihFs =>
      match st, ihFs with
      | .struct_ _ fs, some ts => if MirTy.beqList ts fs then some st else none
      | _, _ => none)
    (fun _ ihEs =>
      match ihEs with
      | some (t0 :: rest) =>
        if rest.all (fun t => MirTy.beq t t0) then some (.array t0 (rest.length + 1)) else none
      | _ => none)
    (fun _ _ _ _ _ _ _ => none)
    (fun mem ptr pt _ _ =>
      if allowLoads then
        match mem, ptr with
        | .entry, .arg k =>
          match Trusted.MirSemantics.getElem? argTys k with
          | some (.ref _ pt') =>
            if MirTy.beq pt' pt && isSimpleLoadPointee pt then some pt else none
          | _ => none
        | _, _ => none
      else none)
    (fun _ _ _ _ => none)
    (fun _ ih =>
      match ih with
      | some (.ref _ (.slice _)) => some tyUsize
      | some (.rawPtr _ (.slice _)) => some tyUsize
      | _ => none)
    (fun _ _ _ _ _ _ _ _ => none)
    (fun _ _ _ _ _ _ _ => none)
    (fun _ _ _ _ => none)
    (some [])
    (fun _ _ ihHd ihTl =>
      match ihHd, ihTl with
      | some t, some ts => some (t :: ts)
      | _, _ => none)

/-- Companion list type inference via `@SymMemV2.rec_1`. -/
noncomputable def symInferTyListAux (allowLoads : Bool) (argTys : List MirTy) : List SymValV2 → Option (List MirTy) :=
  @SymMemV2.rec_1
    (fun _ => Unit) (fun _ => Option MirTy) (fun _ => Option (List MirTy))
    () (fun _ _ _ _ _ _ _ => ())
    (fun k => Trusted.MirSemantics.getElem? argTys k)
    (fun v =>
      match v with
      | .scalar sv => if sv.wf then some (.int sv.width sv.signed) else none
      | .bool _ => some .bool
      | .unit => some .unit
      | _ => none)
    (fun _ ih => match ih with | some .bool => some .bool | _ => none)
    (fun op _ ih =>
      match op, ih with
      | .not, some (.int w false) => some (.int w false)
      | _, _ => none)
    (fun op _ rhs ihL ihR => symInferBinOp op rhs ihL ihR)
    (fun castTy _ ih =>
      match castTy, ih with
      | .int wDst false, some (.int _ false) => some (.int wDst false)
      | _, _ => none)
    (fun idx _ ih =>
      match ih with
      | some (.struct_ _ fs) => Trusted.MirSemantics.getElem? fs idx
      | some (.tuple fs) => Trusted.MirSemantics.getElem? fs idx
      | _ => none)
    (fun len idx _ ih =>
      if Nat.blt idx len then
        match ih with
        | some (.array elemTy len') => if Nat.beq len' len then some elemTy else none
        | _ => none
      else none)
    (fun _ w s _ ih =>
      match s, ih with
      | false, some (.int w' false) =>
        if IntWidth.beq w' w then some (.array tyU8 w.byteSize) else none
      | _, _ => none)
    (fun _ w s _ ih =>
      match s, ih with
      | false, some (.array (.int .i8 false) len) =>
        if Nat.beq len w.byteSize then some (.int w false) else none
      | _, _ => none)
    (fun _ ihFs => match ihFs with | some ts => some (.tuple ts) | none => none)
    (fun st _ ihFs =>
      match st, ihFs with
      | .struct_ _ fs, some ts => if MirTy.beqList ts fs then some st else none
      | _, _ => none)
    (fun _ ihEs =>
      match ihEs with
      | some (t0 :: rest) =>
        if rest.all (fun t => MirTy.beq t t0) then some (.array t0 (rest.length + 1)) else none
      | _ => none)
    (fun _ _ _ _ _ _ _ => none)
    (fun mem ptr pt _ _ =>
      if allowLoads then
        match mem, ptr with
        | .entry, .arg k =>
          match Trusted.MirSemantics.getElem? argTys k with
          | some (.ref _ pt') =>
            if MirTy.beq pt' pt && isSimpleLoadPointee pt then some pt else none
          | _ => none
        | _, _ => none
      else none)
    (fun _ _ _ _ => none)
    (fun _ ih =>
      match ih with
      | some (.ref _ (.slice _)) => some tyUsize
      | some (.rawPtr _ (.slice _)) => some tyUsize
      | _ => none)
    (fun _ _ _ _ _ _ _ _ => none)
    (fun _ _ _ _ _ _ _ => none)
    (fun _ _ _ _ => none)
    (some [])
    (fun _ _ ihHd ihTl =>
      match ihHd, ihTl with
      | some t, some ts => some (t :: ts)
      | _, _ => none)

noncomputable def symInferTy (argTys : List MirTy) (sv : SymValV2) : Option MirTy :=
  symInferTyAux false argTys sv

noncomputable def symInferTyEntry (argTys : List MirTy) (sv : SymValV2) : Option MirTy :=
  symInferTyAux true argTys sv

private theorem symInferTy_arg (al : Bool) (argTys : List MirTy) (k : Nat) :
    symInferTyAux al argTys (.arg k) = Trusted.MirSemantics.getElem? argTys k := rfl
private theorem symInferTy_conc (al : Bool) (argTys : List MirTy) (v : Val) :
    symInferTyAux al argTys (.conc v) =
      (match v with
       | .scalar sv => if sv.wf then some (.int sv.width sv.signed) else none
       | .bool _ => some .bool
       | .unit => some .unit
       | _ => none) := rfl
private theorem symInferTy_boolNot (al : Bool) (argTys : List MirTy) (inner : SymValV2) :
    symInferTyAux al argTys (.boolNot inner) =
      (match symInferTyAux al argTys inner with | some .bool => some .bool | _ => none) := rfl
private theorem symInferTy_unOp (al : Bool) (argTys : List MirTy) (op : UnOp) (inner : SymValV2) :
    symInferTyAux al argTys (.unOp op inner) =
      (match op, symInferTyAux al argTys inner with
       | .not, some (.int w false) => some (.int w false)
       | _, _ => none) := rfl
private theorem symInferTy_binOp (al : Bool) (argTys : List MirTy) (op : BinOp) (lhs rhs : SymValV2) :
    symInferTyAux al argTys (.binOp op lhs rhs) =
      symInferBinOp op rhs (symInferTyAux al argTys lhs) (symInferTyAux al argTys rhs) := rfl
private theorem symInferTy_intCast (al : Bool) (argTys : List MirTy) (castTy : MirTy) (inner : SymValV2) :
    symInferTyAux al argTys (.intCast castTy inner) =
      (match castTy, symInferTyAux al argTys inner with
       | .int wDst false, some (.int _ false) => some (.int wDst false)
       | _, _ => none) := rfl
private theorem symInferTy_projField (al : Bool) (argTys : List MirTy) (idx : Nat) (inner : SymValV2) :
    symInferTyAux al argTys (.projField idx inner) =
      (match symInferTyAux al argTys inner with
       | some (.struct_ _ fs) => Trusted.MirSemantics.getElem? fs idx
       | some (.tuple fs) => Trusted.MirSemantics.getElem? fs idx
       | _ => none) := rfl
private theorem symInferTy_projIndex (al : Bool) (argTys : List MirTy) (len idx : Nat) (inner : SymValV2) :
    symInferTyAux al argTys (.projIndex len idx inner) =
      (if Nat.blt idx len then
         match symInferTyAux al argTys inner with
         | some (.array elemTy len') => if Nat.beq len' len then some elemTy else none
         | _ => none
       else none) := rfl
private theorem symInferTy_intToBytes (al : Bool) (argTys : List MirTy) (e : TargetEndian) (w : IntWidth) (s : Bool) (inner : SymValV2) :
    symInferTyAux al argTys (.intToBytes e w s inner) =
      (match s, symInferTyAux al argTys inner with
       | false, some (.int w' false) =>
         if IntWidth.beq w' w then some (.array tyU8 w.byteSize) else none
       | _, _ => none) := rfl
private theorem symInferTy_intFromBytes (al : Bool) (argTys : List MirTy) (e : TargetEndian) (w : IntWidth) (s : Bool) (inner : SymValV2) :
    symInferTyAux al argTys (.intFromBytes e w s inner) =
      (match s, symInferTyAux al argTys inner with
       | false, some (.array (.int .i8 false) len) =>
         if Nat.beq len w.byteSize then some (.int w false) else none
       | _, _ => none) := rfl
private theorem symInferTy_tuple (al : Bool) (argTys : List MirTy) (fields : List SymValV2) :
    symInferTyAux al argTys (.tuple fields) =
      (match symInferTyListAux al argTys fields with | some ts => some (.tuple ts) | none => none) := rfl
private theorem symInferTy_structVal (al : Bool) (argTys : List MirTy) (st : MirTy) (fields : List SymValV2) :
    symInferTyAux al argTys (.structVal st fields) =
      (match st, symInferTyListAux al argTys fields with
       | .struct_ _ fs, some ts => if MirTy.beqList ts fs then some st else none
       | _, _ => none) := rfl
private theorem symInferTy_array (al : Bool) (argTys : List MirTy) (elems : List SymValV2) :
    symInferTyAux al argTys (.array elems) =
      (match symInferTyListAux al argTys elems with
       | some (t0 :: rest) =>
         if rest.all (fun t => MirTy.beq t t0) then some (.array t0 (rest.length + 1)) else none
       | _ => none) := rfl
private theorem symInferTy_load (al : Bool) (argTys : List MirTy) (mem : SymMemV2) (ptr : SymValV2) (pt : MirTy) :
    symInferTyAux al argTys (.load mem ptr pt) =
      (if al then
        match mem, ptr with
        | .entry, .arg k =>
          match Trusted.MirSemantics.getElem? argTys k with
          | some (.ref _ pt') =>
            if MirTy.beq pt' pt && isSimpleLoadPointee pt then some pt else none
          | _ => none
        | _, _ => none
      else none) := rfl
private theorem symInferTy_sliceLen (al : Bool) (argTys : List MirTy) (inner : SymValV2) :
    symInferTyAux al argTys (.sliceLen inner) =
      (match symInferTyAux al argTys inner with
       | some (.ref _ (.slice _)) => some tyUsize
       | some (.rawPtr _ (.slice _)) => some tyUsize
       | _ => none) := rfl
private theorem symInferTyList_nil (al : Bool) (argTys : List MirTy) :
    symInferTyListAux al argTys [] = some [] := rfl
private theorem symInferTyList_cons (al : Bool) (argTys : List MirTy) (hd : SymValV2) (tl : List SymValV2) :
    symInferTyListAux al argTys (hd :: tl) =
      (match symInferTyAux al argTys hd, symInferTyListAux al argTys tl with
       | some t, some ts => some (t :: ts)
       | _, _ => none) := rfl

/-- Check that every obligation in `obs` is a `.checkVal sv ty` statically
discharged by `symInferTy argTys sv = some ty'`, with `MirTy.beq ty' ty = true`. -/
noncomputable def symObsCheckValOnly (argTys : List MirTy) (obs : List SymObligationV2) : Bool :=
  obs.all fun o =>
    match o with
    | .checkVal sv ty =>
      match symInferTy argTys sv with
      | some ty' => MirTy.beq ty' ty
      | none => false
    | _ => false

theorem mirTy_beqList_eq : ∀ {xs ys : List MirTy}, MirTy.beqList xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    have hP := (Bool.and_eq_true _ _).mp h
    rw [MirTy.beq_iff.mp hP.1, mirTy_beqList_eq hP.2]

private theorem getElem_of_checkValUniformV2 {elemTy : MirTy} :
    ∀ (xs : List Val) (k : Nat), k < xs.length →
      checkValUniformV2 (fun v => checkValV2 v elemTy) xs = true →
      ∃ x, Trusted.MirSemantics.getElem? xs k = some x ∧ checkValV2 x elemTy = true
  | [], _, hk, _ => False.elim (Nat.not_lt_zero _ hk)
  | x :: xr, k, hk, hAll => by
    have hP : checkValV2 x elemTy = true ∧
        checkValUniformV2 (fun v => checkValV2 v elemTy) xr = true :=
      (Bool.and_eq_true _ _).mp hAll
    cases k with
    | zero => exact ⟨x, rfl, hP.1⟩
    | succ k' => exact getElem_of_checkValUniformV2 xr k' (Nat.lt_of_succ_lt_succ hk) hP.2

private theorem byteArrayVals_of_checkValUniformV2 :
    ∀ (xs : List Val),
      checkValUniformV2 (fun v => checkValV2 v tyU8) xs = true →
      ∃ bs : List UInt8, byteArrayVals? xs = some bs
  | [], _ => ⟨[], rfl⟩
  | x :: xr, hAll => by
    have hP : checkValV2 x tyU8 = true ∧
        checkValUniformV2 (fun v => checkValV2 v tyU8) xr = true :=
      (Bool.and_eq_true _ _).mp hAll
    let ⟨bits, hEqB, _, hWfB⟩ := checkValV2_uint_inv hP.1
    subst hEqB
    let ⟨bs, hEx⟩ := byteArrayVals_of_checkValUniformV2 xr hP.2
    refine ⟨UInt8.ofNat bits.toNat :: bs, ?_⟩
    dsimp only [byteArrayVals?]; rw [hWfB, hEx]; rfl

theorem symInferTyAux_sound {al : Bool} {args : List Val} {argTys : List MirTy} {base : MemoryState}
    (hMatch : checkArgsMatchV2 args argTys = true)
    (hLoads : al = true → refsValidInMemList base argTys args = true)
    {sv : SymValV2} {ty : MirTy}
    (hInf : symInferTyAux al argTys sv = some ty) :
    ∃ v, sv.evalFrom args base = some v ∧ checkValV2 v ty = true := by
  have hRec :
      ∀ sv : SymValV2, ∀ (ty : MirTy), symInferTyAux al argTys sv = some ty →
        ∃ v, sv.evalFrom args base = some v ∧ checkValV2 v ty = true :=
    @SymValV2.rec
      (fun _ => True)
      (fun sv => ∀ (ty : MirTy), symInferTyAux al argTys sv = some ty →
        ∃ v, sv.evalFrom args base = some v ∧ checkValV2 v ty = true)
      (fun svs => ∀ (tys : List MirTy), symInferTyListAux al argTys svs = some tys →
        ∃ vs, evalSymValsV2From args base svs = some vs ∧
          checkArgsMatchV2 vs tys = true)
      trivial
      (fun _ _ _ _ _ _ _ => trivial)
      (fun k ty hI => by
        rw [symInferTy_arg] at hI
        let ⟨v, hGet, hChk⟩ := checkArgsMatchV2_getElem hMatch hI
        exact ⟨v, by rw [SymValV2.evalFrom_arg, hGet], hChk⟩)
      (fun v ty hI => by
        rw [symInferTy_conc] at hI
        cases v with
        | scalar sv =>
          dsimp only at hI
          cases hWf : sv.wf with
          | false => rw [hWf] at hI; cases hI
          | true =>
            rw [hWf] at hI; cases hI
            exact ⟨.scalar sv, SymValV2.evalFrom_conc args base (.scalar sv),
                   checkValV2_scalar_of_wf sv hWf⟩
        | bool b => cases hI; exact ⟨.bool b, SymValV2.evalFrom_conc args base (.bool b), rfl⟩
        | unit => cases hI; exact ⟨.unit, SymValV2.evalFrom_conc args base .unit, rfl⟩
        | _ => cases hI)
      (fun inner ih ty hI => by
        rw [symInferTy_boolNot] at hI
        cases hIn : symInferTyAux al argTys inner with
        | none => rw [hIn] at hI; cases hI
        | some tI =>
          rw [hIn] at hI
          cases tI <;> try cases hI
          let ⟨v, hEv, hChk⟩ := ih .bool hIn
          cases v with
          | bool b => exact ⟨.bool (!b), by rw [SymValV2.evalFrom_boolNot, hEv]; rfl, rfl⟩
          | boxPtr _ len => cases len <;> cases hChk
          | optionVal o => cases o <;> cases hChk
          | _ => cases hChk)
      (fun op inner ih ty hI => by
        rw [symInferTy_unOp] at hI
        cases op <;> try cases hI
        cases hIn : symInferTyAux al argTys inner with
        | none => rw [hIn] at hI; cases hI
        | some tI =>
          rw [hIn] at hI
          cases tI <;> try cases hI
          rename_i w s; cases s <;> try cases hI
          let ⟨v, hEv, hChk⟩ := ih (.int w false) hIn
          let ⟨bits, hEq, _, _⟩ := checkValV2_uint_inv hChk
          subst hEq
          refine ⟨.scalar ⟨w, false, truncateBits w (bvOfInt 128 (intNot (decodeScalar ⟨w, false, bits⟩)))⟩, ?_,
                  checkValV2_scalar_truncate w false _⟩
          rw [SymValV2.evalFrom_unOp, hEv]
          dsimp only [valUnOp?, evalUnOp]
          rw [truncateScalar_unsigned_eq])
      (fun op lhs rhs ihL ihR ty hI => by
        rw [symInferTy_binOp] at hI
        dsimp only [symInferBinOp] at hI
        cases op with
        | shl =>
          cases hL : symInferTyAux al argTys lhs <;> rw [hL] at hI <;> try cases hI
          rename_i tL; cases tL <;> try cases hI
          rename_i w s; cases s <;> try cases hI
          cases rhs <;> try cases hI
          rename_i rv; cases rv <;> try cases hI
          rename_i rsv
          dsimp only at hI
          cases hC : (rsv.wf &&
              (if rsv.signed then Nat.blt rsv.bits.toNat (intWidthHalfModulus rsv.width)
               else Nat.blt rsv.bits.toNat (intWidthModulus rsv.width))) with
          | false => rw [hC] at hI; cases hI
          | true =>
            rw [hC] at hI; cases hI
            have hP := (Bool.and_eq_true _ _).mp hC
            let ⟨vL, hEvL, hChkL⟩ := ihL (.int w false) hL
            let ⟨lbits, hEqL, hLtL, _⟩ := checkValV2_uint_inv hChkL
            subst hEqL
            have hDecR : decodeScalar rsv = Int.ofNat rsv.bits.toNat := by
              cases hRs : rsv.signed with
              | false =>
                rw [hRs] at hP
                have hLtR := (nat_blt_iff _ _).mp hP.2
                cases rsv; dsimp only at hRs hLtR; subst hRs
                exact decodeScalar_unsigned_of_lt hLtR
              | true =>
                rw [hRs] at hP
                have hLtR := (nat_blt_iff _ _).mp hP.2
                cases rsv; dsimp only at hRs hLtR; subst hRs
                exact decodeScalar_signed_of_lt_half hLtR
            have hEval := evalBinOp_shl_unsigned_of_decode_eq w rsv.width rsv.signed hLtL hDecR
            have hResLt : Nat.mod (Nat.shiftLeft lbits.toNat (Nat.mod rsv.bits.toNat w.bitWidth))
                (intWidthModulus w) < intWidthModulus w :=
              Nat.mod_lt _ (intWidth_modulus_pos w)
            refine ⟨_, ?_, checkValV2_unsigned_of_lt hResLt⟩
            rw [SymValV2.evalFrom_binOp, hEvL, SymValV2.evalFrom_conc]
            dsimp only [valBinOp?]; rw [hEval]
        | shr =>
          cases hL : symInferTyAux al argTys lhs <;> rw [hL] at hI <;> try cases hI
          rename_i tL; cases tL <;> try cases hI
          rename_i w s; cases s <;> try cases hI
          cases rhs <;> try cases hI
          rename_i rv; cases rv <;> try cases hI
          rename_i rsv
          dsimp only at hI
          cases hC : (rsv.wf &&
              (if rsv.signed then Nat.blt rsv.bits.toNat (intWidthHalfModulus rsv.width)
               else Nat.blt rsv.bits.toNat (intWidthModulus rsv.width))) with
          | false => rw [hC] at hI; cases hI
          | true =>
            rw [hC] at hI; cases hI
            have hP := (Bool.and_eq_true _ _).mp hC
            let ⟨vL, hEvL, hChkL⟩ := ihL (.int w false) hL
            let ⟨lbits, hEqL, hLtL, _⟩ := checkValV2_uint_inv hChkL
            subst hEqL
            have hDecR : decodeScalar rsv = Int.ofNat rsv.bits.toNat := by
              cases hRs : rsv.signed with
              | false =>
                rw [hRs] at hP
                have hLtR := (nat_blt_iff _ _).mp hP.2
                cases rsv; dsimp only at hRs hLtR; subst hRs
                exact decodeScalar_unsigned_of_lt hLtR
              | true =>
                rw [hRs] at hP
                have hLtR := (nat_blt_iff _ _).mp hP.2
                cases rsv; dsimp only at hRs hLtR; subst hRs
                exact decodeScalar_signed_of_lt_half hLtR
            have hEval := evalBinOp_shr_unsigned_of_decode_eq w rsv.width rsv.signed hLtL hDecR
            have hResLt : Nat.shiftRight lbits.toNat (Nat.mod rsv.bits.toNat w.bitWidth) <
                intWidthModulus w :=
              Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hLtL
            refine ⟨_, ?_, checkValV2_unsigned_of_lt hResLt⟩
            rw [SymValV2.evalFrom_binOp, hEvL, SymValV2.evalFrom_conc]
            dsimp only [valBinOp?]; rw [hEval]
        | bitAnd | bitOr | bitXor | add | sub | mul =>
          cases hL : symInferTyAux al argTys lhs <;> rw [hL] at hI <;> try cases hI
          rename_i tL; cases tL <;> try cases hI
          rename_i w1 s1; cases s1 <;> try cases hI
          cases hR : symInferTyAux al argTys rhs <;> rw [hR] at hI <;> try cases hI
          rename_i tR; cases tR <;> try cases hI
          rename_i w2 s2; cases s2 <;> try cases hI
          dsimp only at hI
          cases hWeq : IntWidth.beq w1 w2 with
          | false => rw [hWeq] at hI; cases hI
          | true =>
            rw [hWeq] at hI; cases hI
            have hw : w1 = w2 := by cases w1 <;> cases w2 <;> first | rfl | cases hWeq
            subst hw
            let ⟨vL, hEvL, hChkL⟩ := ihL (.int w1 false) hL
            let ⟨vR, hEvR, hChkR⟩ := ihR (.int w1 false) hR
            let ⟨lbits, hEqL, hLtL, _⟩ := checkValV2_uint_inv hChkL
            let ⟨rbits, hEqR, hLtR, _⟩ := checkValV2_uint_inv hChkR
            subst hEqL; subst hEqR
            first
            | (refine ⟨_, ?_, checkValV2_scalar_truncate w1 false (BitVec.ofNat 128 (Nat.land lbits.toNat rbits.toNat))⟩
               rw [SymValV2.evalFrom_binOp, hEvL, hEvR]; dsimp only [valBinOp?]
               rw [evalBinOp_bitAnd_eq w1 false _ _ hLtL hLtR])
            | (refine ⟨_, ?_, checkValV2_scalar_truncate w1 false (BitVec.ofNat 128 (Nat.lor lbits.toNat rbits.toNat))⟩
               rw [SymValV2.evalFrom_binOp, hEvL, hEvR]; dsimp only [valBinOp?]
               rw [evalBinOp_bitOr_eq w1 false _ _ hLtL hLtR])
            | (refine ⟨_, ?_, checkValV2_scalar_truncate w1 false (BitVec.ofNat 128 (Nat.xor lbits.toNat rbits.toNat))⟩
               rw [SymValV2.evalFrom_binOp, hEvL, hEvR]; dsimp only [valBinOp?]
               rw [evalBinOp_bitXor_eq w1 false _ _ hLtL hLtR])
            | (refine ⟨_, ?_, checkValV2_scalar_truncate w1 false (bvOfInt 128 (decodeScalar ⟨w1, false, lbits⟩ + decodeScalar ⟨w1, false, rbits⟩))⟩
               rw [SymValV2.evalFrom_binOp, hEvL, hEvR]; dsimp only [valBinOp?]
               rw [evalBinOp_add_eq w1 false _ _])
            | (refine ⟨_, ?_, checkValV2_scalar_truncate w1 false (bvOfInt 128 (decodeScalar ⟨w1, false, lbits⟩ - decodeScalar ⟨w1, false, rbits⟩))⟩
               rw [SymValV2.evalFrom_binOp, hEvL, hEvR]; dsimp only [valBinOp?]
               rw [evalBinOp_sub_eq w1 false _ _])
            | (refine ⟨_, ?_, checkValV2_scalar_truncate w1 false (bvOfInt 128 (decodeScalar ⟨w1, false, lbits⟩ * decodeScalar ⟨w1, false, rbits⟩))⟩
               rw [SymValV2.evalFrom_binOp, hEvL, hEvR]; dsimp only [valBinOp?]
               rw [evalBinOp_mul_eq w1 false _ _])
        | eq | ne | lt | le | gt | ge =>
          cases hL : symInferTyAux al argTys lhs <;> rw [hL] at hI <;> try cases hI
          rename_i tL; cases tL <;> try cases hI
          rename_i w1 s1; cases s1 <;> try cases hI
          cases hR : symInferTyAux al argTys rhs <;> rw [hR] at hI <;> try cases hI
          rename_i tR; cases tR <;> try cases hI
          rename_i w2 s2; cases s2 <;> try cases hI
          dsimp only at hI
          cases hWeq : IntWidth.beq w1 w2 with
          | false => rw [hWeq] at hI; cases hI
          | true =>
            rw [hWeq] at hI; cases hI
            have hw : w1 = w2 := by cases w1 <;> cases w2 <;> first | rfl | cases hWeq
            subst hw
            let ⟨vL, hEvL, hChkL⟩ := ihL (.int w1 false) hL
            let ⟨vR, hEvR, hChkR⟩ := ihR (.int w1 false) hR
            let ⟨lbits, hEqL, _, _⟩ := checkValV2_uint_inv hChkL
            let ⟨rbits, hEqR, _, _⟩ := checkValV2_uint_inv hChkR
            subst hEqL; subst hEqR
            have hSame : (!(IntWidth.beq w1 w1 && (false == false))) = false := by
              have hw' : IntWidth.beq w1 w1 = true := by cases w1 <;> rfl
              rw [hw']; rfl
            let lInt := decodeScalar ⟨w1, false, lbits⟩
            let rInt := decodeScalar ⟨w1, false, rbits⟩
            first
            | (refine ⟨.bool (lInt == rInt), ?_, rfl⟩
               rw [SymValV2.evalFrom_binOp, hEvL, hEvR]; dsimp only [valBinOp?, evalBinOp]
               rw [ite_bool_false (b := BinOp.isShift .eq) rfl, ite_bool_false hSame])
            | (refine ⟨.bool (lInt != rInt), ?_, rfl⟩
               rw [SymValV2.evalFrom_binOp, hEvL, hEvR]; dsimp only [valBinOp?, evalBinOp]
               rw [ite_bool_false (b := BinOp.isShift .ne) rfl, ite_bool_false hSame])
            | (refine ⟨.bool (decide (lInt < rInt)), ?_, rfl⟩
               rw [SymValV2.evalFrom_binOp, hEvL, hEvR]; dsimp only [valBinOp?, evalBinOp]
               rw [ite_bool_false (b := BinOp.isShift .lt) rfl, ite_bool_false hSame])
            | (refine ⟨.bool (decide (lInt ≤ rInt)), ?_, rfl⟩
               rw [SymValV2.evalFrom_binOp, hEvL, hEvR]; dsimp only [valBinOp?, evalBinOp]
               rw [ite_bool_false (b := BinOp.isShift .le) rfl, ite_bool_false hSame])
            | (refine ⟨.bool (decide (lInt > rInt)), ?_, rfl⟩
               rw [SymValV2.evalFrom_binOp, hEvL, hEvR]; dsimp only [valBinOp?, evalBinOp]
               rw [ite_bool_false (b := BinOp.isShift .gt) rfl, ite_bool_false hSame])
            | (refine ⟨.bool (decide (lInt ≥ rInt)), ?_, rfl⟩
               rw [SymValV2.evalFrom_binOp, hEvL, hEvR]; dsimp only [valBinOp?, evalBinOp]
               rw [ite_bool_false (b := BinOp.isShift .ge) rfl, ite_bool_false hSame])
        | _ => cases hI)
      (fun castTy inner ih ty hI => by
        rw [symInferTy_intCast] at hI
        cases castTy <;> try cases hI
        rename_i wDst sDst; cases sDst <;> try cases hI
        cases hIn : symInferTyAux al argTys inner with
        | none => rw [hIn] at hI; cases hI
        | some tI =>
          rw [hIn] at hI
          cases tI <;> try cases hI
          rename_i wSrc sSrc; cases sSrc <;> try cases hI
          let ⟨v, hEv, hChk⟩ := ih (.int wSrc false) hIn
          let ⟨bits, hEq, _, _⟩ := checkValV2_uint_inv hChk
          subst hEq
          refine ⟨.scalar ⟨wDst, false, BitVec.ofNat 128 ((bits.toNat % intWidthModulus wSrc) % intWidthModulus wDst)⟩, ?_,
                  checkValV2_unsigned_of_lt (Nat.mod_lt _ (intWidth_modulus_pos wDst))⟩
          rw [SymValV2.evalFrom_intCast, hEv]
          dsimp only [valIntCast?]
          rw [evalIntToIntCast_unsigned wSrc wDst false bits]; rfl)
      (fun idx inner ih ty hI => by
        rw [symInferTy_projField] at hI
        cases hIn : symInferTyAux al argTys inner with
        | none => rw [hIn] at hI; cases hI
        | some tI =>
          rw [hIn] at hI
          cases tI <;> try cases hI
          · rename_i fs
            let ⟨v, hEv, hChk⟩ := ih (.tuple fs) hIn
            let ⟨vs, hEqV, hVs⟩ := checkValV2_tuple_inv hChk
            subst hEqV
            rw [checkValV2List_eq_checkArgsMatchV2] at hVs
            let ⟨x, hGetX, hChkX⟩ := checkArgsMatchV2_getElem hVs hI
            refine ⟨x, ?_, hChkX⟩
            rw [SymValV2.evalFrom_projField, hEv]; exact hGetX
          · rename_i lay fs
            let ⟨v, hEv, hChk⟩ := ih (.struct_ lay fs) hIn
            let ⟨vs, hEqV, hVs⟩ := checkValV2_struct_inv hChk
            subst hEqV
            rw [checkValV2List_eq_checkArgsMatchV2] at hVs
            let ⟨x, hGetX, hChkX⟩ := checkArgsMatchV2_getElem hVs hI
            refine ⟨x, ?_, hChkX⟩
            rw [SymValV2.evalFrom_projField, hEv]; exact hGetX)
      (fun len idx inner ih ty hI => by
        rw [symInferTy_projIndex] at hI
        cases hLt : Nat.blt idx len with
        | false => rw [hLt] at hI; cases hI
        | true =>
          rw [hLt] at hI
          cases hIn : symInferTyAux al argTys inner with
          | none => rw [hIn] at hI; cases hI
          | some tI =>
            rw [hIn] at hI
            cases tI <;> try cases hI
            rename_i elemTy len'
            dsimp only at hI
            cases hEqL : Nat.beq len' len with
            | false => rw [hEqL] at hI; cases hI
            | true =>
              rw [hEqL] at hI; cases hI
              have hL : len' = len := Nat.eq_of_beq_eq_true hEqL
              subst hL
              let ⟨v, hEv, hChk⟩ := ih (.array ty len') hIn
              let ⟨vs, hEqV, hVsLen, hVsAll⟩ := checkValV2_array_inv hChk
              subst hEqV
              have hIdxLt : idx < vs.length := by rw [hVsLen]; exact (nat_blt_iff _ _).mp hLt
              let ⟨x, hGetX, hChkX⟩ := getElem_of_checkValUniformV2 vs idx hIdxLt hVsAll
              refine ⟨x, ?_, hChkX⟩
              rw [SymValV2.evalFrom_projIndex, hEv]
              dsimp only [valProjIndex?]
              rw [hVsLen, Nat.beq_refl]; exact hGetX)
      (fun endian w s inner ih ty hI => by
        rw [symInferTy_intToBytes] at hI
        cases s <;> try cases hI
        cases hIn : symInferTyAux al argTys inner with
        | none => rw [hIn] at hI; cases hI
        | some tI =>
          rw [hIn] at hI
          cases tI <;> try cases hI
          rename_i w' s'; cases s' <;> try cases hI
          dsimp only at hI
          cases hWeq : IntWidth.beq w' w with
          | false => rw [hWeq] at hI; cases hI
          | true =>
            rw [hWeq] at hI; cases hI
            have hw : w' = w := by cases w' <;> cases w <;> first | rfl | cases hWeq
            subst hw
            let ⟨v, hEv, hChk⟩ := ih (.int w' false) hIn
            let ⟨bits, hEq, _, hWf⟩ := checkValV2_uint_inv hChk
            subst hEq
            have hLen : (encodeUInt endian w'.byteSize bits.toNat).length = w'.byteSize := by
              cases endian <;> cases w' <;> rfl
            refine ⟨bytesVal (encodeUInt endian w'.byteSize bits.toNat), ?_, ?_⟩
            · rw [SymValV2.evalFrom_intToBytes, hEv]
              dsimp only [valIntToBytes?, bytesVal, byteVal]
              have hSelf : IntWidth.beq w' w' = true := by cases w' <;> rfl
              rw [hSelf, hWf]; rfl
            · have hC := checkValV2_bytesVal (encodeUInt endian w'.byteSize bits.toNat)
              rw [hLen] at hC; exact hC)
      (fun endian w s inner ih ty hI => by
        rw [symInferTy_intFromBytes] at hI
        cases s <;> try cases hI
        cases hIn : symInferTyAux al argTys inner with
        | none => rw [hIn] at hI; cases hI
        | some tI =>
          rw [hIn] at hI
          cases tI <;> try cases hI
          rename_i elemTy len
          cases elemTy <;> try cases hI
          rename_i ew es; cases ew <;> try cases hI
          cases es <;> try cases hI
          dsimp only at hI
          cases hLeq : Nat.beq len w.byteSize with
          | false => rw [hLeq] at hI; cases hI
          | true =>
            rw [hLeq] at hI; cases hI
            have hL : len = w.byteSize := Nat.eq_of_beq_eq_true hLeq
            subst hL
            let ⟨v, hEv, hChk⟩ := ih (.array tyU8 w.byteSize) hIn
            let ⟨vs, hEqV, hVsLen, hVsAll⟩ := checkValV2_array_inv hChk
            subst hEqV
            let ⟨bs, hBs⟩ := byteArrayVals_of_checkValUniformV2 vs hVsAll
            refine ⟨.scalar ⟨w, false, truncateBits w (BitVec.ofNat 128 (decodeUInt endian bs))⟩,
                    ?_, checkValV2_scalar_truncate w false _⟩
            rw [SymValV2.evalFrom_intFromBytes, hEv]
            dsimp only [valIntFromBytes?]
            rw [hVsLen, Nat.beq_refl, hBs]; rfl)
      (fun fields ihFields ty hI => by
        rw [symInferTy_tuple] at hI
        cases hTs : symInferTyListAux al argTys fields with
        | none => rw [hTs] at hI; cases hI
        | some ts =>
          rw [hTs] at hI; cases hI
          let ⟨vs, hEv, hChk⟩ := ihFields ts hTs
          refine ⟨.tuple vs, by rw [SymValV2.evalFrom_tuple, hEv], ?_⟩
          rw [checkValV2_tuple_eq, checkValV2List_eq_checkArgsMatchV2]; exact hChk)
      (fun st fields ihFields ty hI => by
        rw [symInferTy_structVal] at hI
        cases st <;> try cases hI
        rename_i lay fs
        cases hTs : symInferTyListAux al argTys fields with
        | none => rw [hTs] at hI; cases hI
        | some ts =>
          rw [hTs] at hI
          dsimp only at hI
          cases hEq : MirTy.beqList ts fs with
          | false => rw [hEq] at hI; cases hI
          | true =>
            rw [hEq] at hI; cases hI
            have hTsEq := mirTy_beqList_eq hEq
            subst hTsEq
            let ⟨vs, hEv, hChk⟩ := ihFields ts hTs
            refine ⟨.tuple vs, by rw [SymValV2.evalFrom_structVal, hEv], ?_⟩
            rw [checkValV2_struct_eq, checkValV2List_eq_checkArgsMatchV2]; exact hChk)
      (fun elems ihElems ty hI => by
        rw [symInferTy_array] at hI
        cases hTs : symInferTyListAux al argTys elems with
        | none => rw [hTs] at hI; cases hI
        | some ts =>
          rw [hTs] at hI
          cases ts with
          | nil => cases hI
          | cons t0 rest =>
            dsimp only at hI
            cases hAll : rest.all (fun t => MirTy.beq t t0) with
            | false => rw [hAll] at hI; cases hI
            | true =>
              rw [hAll] at hI; cases hI
              let ⟨vs, hEv, hChk⟩ := ihElems (t0 :: rest) hTs
              have hToArr : ∀ (xs : List Val) (ts' : List MirTy),
                  checkArgsMatchV2 xs ts' = true →
                  ts'.all (fun t => MirTy.beq t t0) = true →
                  xs.length = ts'.length ∧
                  checkValUniformV2 (fun x => checkValV2 x t0) xs = true := by
                intro xs
                induction xs with
                | nil =>
                  intro ts' hM _
                  cases ts' with
                  | nil => exact ⟨rfl, rfl⟩
                  | cons _ _ => cases hM
                | cons x xr ihX =>
                  intro ts' hM hA
                  cases ts' with
                  | nil => cases hM
                  | cons th tr =>
                    have hPM := (Bool.and_eq_true _ _).mp hM
                    have hPA := (Bool.and_eq_true _ _).mp hA
                    have hEqT := MirTy.beq_iff.mp hPA.1
                    subst hEqT
                    let ⟨hL, hAl⟩ := ihX tr hPM.2 hPA.2
                    refine ⟨congrArg Nat.succ hL, ?_⟩
                    change (checkValV2 x th && checkValUniformV2 (fun v => checkValV2 v th) xr) = true
                    rw [hPM.1, hAl]; rfl
              have hAllFull : (t0 :: rest).all (fun t => MirTy.beq t t0) = true := by
                dsimp only [List.all]; rw [MirTy.beq_iff.mpr rfl, hAll]; rfl
              let ⟨hL, hAl⟩ := hToArr vs (t0 :: rest) hChk hAllFull
              refine ⟨.array vs, by rw [SymValV2.evalFrom_array, hEv], ?_⟩
              rw [checkValV2_array_eq, hL]
              dsimp only [List.length]
              rw [Nat.beq_refl, hAl]; rfl)
      (fun _ _ _ _ _ _ _ _ h => by cases h)
      (fun mem ptr pt _ _ ty hI => by
        rw [symInferTy_load] at hI
        cases hAl : al with
        | false => rw [hAl] at hI; cases hI
        | true =>
          rw [hAl, ite_bool_true rfl] at hI
          cases mem with
          | store _ _ _ _ => cases hI
          | entry =>
            cases ptr with
            | arg k =>
              dsimp only at hI
              cases hGet : Trusted.MirSemantics.getElem? argTys k with
              | none => rw [hGet] at hI; cases hI
              | some aTy =>
                rw [hGet] at hI
                cases aTy <;> try cases hI
                rename_i rm pt'
                dsimp only at hI
                cases hCond : (MirTy.beq pt' pt && isSimpleLoadPointee pt) with
                | false => rw [hCond] at hI; cases hI
                | true =>
                  rw [hCond] at hI; cases hI
                  have hP := (Bool.and_eq_true _ _).mp hCond
                  have hPtEq := MirTy.beq_iff.mp hP.1
                  subst hPtEq
                  let ⟨vA, hGetA, hChkA⟩ := checkArgsMatchV2_getElem hMatch hGet
                  let ⟨vR, hGetR, hRefR⟩ := refsValidInMemList_getElem (hLoads hAl) hGet
                  rw [hGetA] at hGetR; cases hGetR
                  have hIsPtr : ∃ pv, vA = .ptr pv := by
                    cases pt' with
                    | array _ _ => let ⟨pv, hpv, _⟩ := checkValV2_ref_array_inv hChkA; exact ⟨pv, hpv⟩
                    | struct_ _ _ => let ⟨pv, hpv, _⟩ := checkValV2_ref_struct_inv hChkA; exact ⟨pv, hpv⟩
                    | _ => cases hP.2
                  let ⟨pv, hPv⟩ := hIsPtr
                  subst hPv
                  let ⟨v, hRead, hChkV⟩ := refValid_simplePointee_read hP.2 hRefR
                  refine ⟨v, ?_, hChkV⟩
                  rw [SymValV2.evalFrom_load]
                  dsimp only [SymMemV2.evalFrom, symTermEvalPack]
                  rw [SymValV2.evalFrom_arg, hGetA]
                  dsimp only [valLoadMem?]
                  rw [hRead]
            | _ => cases hI)
      (fun _ _ _ _ _ h => by cases h)
      (fun inner ih ty hI => by
        rw [symInferTy_sliceLen] at hI
        cases hIn : symInferTyAux al argTys inner with
        | none => rw [hIn] at hI; cases hI
        | some tI =>
          rw [hIn] at hI
          cases tI <;> try cases hI
          · rename_i rm pt
            cases pt <;> try cases hI
            rename_i elem
            let ⟨v, hEv, hChk⟩ := ih (.ref rm (.slice elem)) hIn
            have hSl : ∃ ptr len, v = .slicePtr ptr len := by
              cases v with
              | slicePtr ptr len => exact ⟨ptr, len, rfl⟩
              | boxPtr _ ov => cases ov <;> cases hChk
              | optionVal ov => cases ov <;> cases hChk
              | _ => cases hChk
            let ⟨ptr, len, hV⟩ := hSl
            subst hV
            have hLt : len.toNat < Nat.pow 2 64 := u64_toNat_lt len
            refine ⟨usizeVal len.toNat, ?_, checkValV2_unsigned_of_lt (w := .isize) hLt⟩
            rw [SymValV2.evalFrom_sliceLen, hEv]
            dsimp only [valSliceLen?, usizeVal]
            rw [truncateBits_of_toNat_lt (by rw [bv_toNat_ofNat_of_lt (Nat.lt_trans hLt (by decide))]; exact hLt)]
          · rename_i rm pt
            cases pt <;> try cases hI
            rename_i elem
            let ⟨v, hEv, hChk⟩ := ih (.rawPtr rm (.slice elem)) hIn
            have hSl : ∃ ptr len, v = .slicePtr ptr len := by
              cases v with
              | slicePtr ptr len => exact ⟨ptr, len, rfl⟩
              | boxPtr _ ov => cases ov <;> cases hChk
              | optionVal ov => cases ov <;> cases hChk
              | _ => cases hChk
            let ⟨ptr, len, hV⟩ := hSl
            subst hV
            have hLt : len.toNat < Nat.pow 2 64 := u64_toNat_lt len
            refine ⟨usizeVal len.toNat, ?_, checkValV2_unsigned_of_lt (w := .isize) hLt⟩
            rw [SymValV2.evalFrom_sliceLen, hEv]
            dsimp only [valSliceLen?, usizeVal]
            rw [truncateBits_of_toNat_lt (by rw [bv_toNat_ofNat_of_lt (Nat.lt_trans hLt (by decide))]; exact hLt)])
      (fun _ _ _ _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ _ h => by cases h)
      (fun tys h => by rw [symInferTyList_nil] at h; cases h; exact ⟨[], rfl, rfl⟩)
      (fun hd tl ihHd ihTl tys h => by
        rw [symInferTyList_cons] at h
        cases h1 : symInferTyAux al argTys hd with
        | none => rw [h1] at h; cases h
        | some t =>
          rw [h1] at h
          cases h2 : symInferTyListAux al argTys tl with
          | none => rw [h2] at h; cases h
          | some ts =>
            rw [h2] at h; cases h
            let ⟨v, hEvV, hChkV⟩ := ihHd t h1
            let ⟨vs, hEvVs, hChkVs⟩ := ihTl ts h2
            refine ⟨v :: vs, ?_, ?_⟩
            · change (match hd.evalFrom args base with
                | none => none
                | some x => match evalSymValsV2From args base tl with
                  | none => none
                  | some xs => some (x :: xs)) = some (v :: vs)
              rw [hEvV, hEvVs]
            · dsimp only [checkArgsMatchV2]; rw [hChkV, hChkVs]; rfl)
  exact hRec sv ty hInf

theorem symInferTy_sound {args : List Val} {argTys : List MirTy} {base : MemoryState}
    (hMatch : checkArgsMatchV2 args argTys = true)
    {sv : SymValV2} {ty : MirTy}
    (hInf : symInferTy argTys sv = some ty) :
    ∃ v, sv.evalFrom args base = some v ∧ checkValV2 v ty = true :=
  symInferTyAux_sound hMatch (fun h => by cases h) hInf

/-- Type compatibility for `checkValV2`: equal types, or slice references
reborrowed/cast to slice references or raw slice pointers with the same element type. -/
noncomputable def symTyCompat (inferred target : MirTy) : Bool :=
  if MirTy.beq inferred target then true
  else
    match inferred, target with
    | .ref _ (.slice e1), .ref _ (.slice e2) => MirTy.beq e1 e2
    | .ref _ (.slice e1), .rawPtr _ (.slice e2) => MirTy.beq e1 e2
    | _, _ => false

theorem checkValV2_of_symTyCompat {v : Val} {t1 t2 : MirTy}
    (hC : checkValV2 v t1 = true) (hCompat : symTyCompat t1 t2 = true) :
    checkValV2 v t2 = true := by
  unfold symTyCompat at hCompat
  cases hEq : MirTy.beq t1 t2 with
  | true =>
    have hT := MirTy.beq_iff.mp hEq
    subst hT; exact hC
  | false =>
    rw [ite_bool_false hEq] at hCompat
    cases t1 <;> try cases hCompat
    rename_i rm1 pt1
    cases pt1 <;> try cases hCompat
    cases t2 <;> try cases hCompat
    · rename_i rm2 pt2
      cases pt2 <;> try cases hCompat
      cases v with
      | slicePtr _ _ => exact hC
      | boxPtr _ ov => cases ov <;> cases hC
      | optionVal ov => cases ov <;> cases hC
      | _ => cases hC
    · rename_i rm2 pt2
      cases pt2 <;> try cases hCompat
      cases v with
      | slicePtr _ _ => exact hC
      | boxPtr _ ov => cases ov <;> cases hC
      | optionVal ov => cases ov <;> cases hC
      | _ => cases hC

theorem symInferTyEntry_sound {args : List Val} {argTys : List MirTy} {base : MemoryState}
    (hMatch : checkArgsMatchV2 args argTys = true)
    (hRefs : refsValidInMemList base argTys args = true)
    {sv : SymValV2} {ty : MirTy}
    (hInf : symInferTyEntry argTys sv = some ty) :
    ∃ v, sv.evalFrom args base = some v ∧ checkValV2 v ty = true :=
  symInferTyAux_sound hMatch (fun _ => hRefs) hInf

/-- Soundness of `symObsCheckValOnly`: a single `rfl` discharges every
`.checkVal` obligation in `obs` simultaneously. -/
theorem symObsCheckValOnly_sound {args : List Val} {argTys : List MirTy} {base : MemoryState}
    {obs : List SymObligationV2}
    (hMatch : checkArgsMatchV2 args argTys = true)
    (hOk : symObsCheckValOnly argTys obs = true) :
    symObligationsHoldV2From args base obs := by
  induction obs with
  | nil => trivial
  | cons o rest ih =>
    have hP := (Bool.and_eq_true _ _).mp hOk
    refine ⟨?_, ih hP.2⟩
    cases o with
    | checkVal sv ty =>
      dsimp only at hP
      cases hInf : symInferTy argTys sv with
      | none => rw [hInf] at hP; cases hP.1
      | some ty' =>
        rw [hInf] at hP
        have hEq := MirTy.beq_iff.mp hP.1
        subst hEq
        exact symInferTy_sound hMatch hInf
    | _ => cases hP.1

/-! ## 4. Entry-Reference & Entry-Load Obligations (`symObsCheckEntry`) -/

/-- Check that every obligation in `obs` is a `.checkVal` (allowing entry deref
loads), a `.reborrowValid .entry` of a matching entry reference parameter, a
`.refsValid (.arg k) ty .entry`, or a `.readable .entry (.arg k) pt` of a simple
pointee type. -/
noncomputable def symObsCheckEntry (argTys : List MirTy) (obs : List SymObligationV2) : Bool :=
  obs.all fun o =>
    match o with
    | .checkVal sv ty =>
      match symInferTyEntry argTys sv with
      | some ty' => MirTy.beq ty' ty
      | none => false
    | .reborrowValid .entry reqMut pt (.arg k) =>
      match Trusted.MirSemantics.getElem? argTys k with
      | some (.ref srcMut pt') =>
        MirTy.beq pt' pt && !MirTy.beq pt .fmtFormatter &&
          !(Mutability.beq srcMut .shared && Mutability.beq reqMut .mut)
      | _ => false
    | .refsValid (.arg k) ty .entry =>
      match Trusted.MirSemantics.getElem? argTys k with
      | some ty' => MirTy.beq ty' ty
      | none => false
    | .readable .entry (.arg k) pt =>
      match Trusted.MirSemantics.getElem? argTys k with
      | some (.ref _ pt') => MirTy.beq pt' pt && isSimpleLoadPointee pt
      | _ => false
    | _ => false

theorem symObsCheckEntry_sound {args : List Val} {argTys : List MirTy} {base : MemoryState}
    {obs : List SymObligationV2}
    (hMatch : checkArgsMatchV2 args argTys = true)
    (hRefs : refsValidInMemList base argTys args = true)
    (hOk : symObsCheckEntry argTys obs = true) :
    symObligationsHoldV2From args base obs := by
  induction obs with
  | nil => trivial
  | cons o rest ih =>
    have hP := (Bool.and_eq_true _ _).mp hOk
    refine ⟨?_, ih hP.2⟩
    cases o with
    | checkVal sv ty =>
      dsimp only at hP
      cases hInf : symInferTyEntry argTys sv with
      | none => rw [hInf] at hP; cases hP.1
      | some ty' =>
        rw [hInf] at hP
        have hEq := MirTy.beq_iff.mp hP.1
        subst hEq
        exact symInferTyEntry_sound hMatch hRefs hInf
    | reborrowValid m reqMut pt sv =>
      cases m with
      | store _ _ _ _ => dsimp only at hP; cases hP.1
      | entry =>
        cases sv <;> (dsimp only at hP; try cases hP.1)
        rename_i k
        cases hGet : Trusted.MirSemantics.getElem? argTys k with
        | none => rw [hGet] at hP; cases hP.1
        | some aTy =>
          rw [hGet] at hP
          cases aTy <;> try cases hP.1
          rename_i srcMut pt'
          have hC1 := (Bool.and_eq_true _ _).mp hP.1
          have hC0 := (Bool.and_eq_true _ _).mp hC1.1
          have hPtEq := MirTy.beq_iff.mp hC0.1
          subst hPtEq
          have hNotFmt : MirTy.beq pt' .fmtFormatter = false := by
            cases hF : MirTy.beq pt' .fmtFormatter with
            | false => rfl
            | true => rw [hF] at hC0; cases hC0.2
          let ⟨v, hGetV, hRefV⟩ := refsValidInMemList_getElem hRefs hGet
          have hOkV := refValidInMem_of_refsValidInMem hRefV
          refine ⟨base, v, rfl, by rw [SymValV2.evalFrom_arg, hGetV], ?_⟩
          cases srcMut with
          | shared =>
            cases reqMut with
            | shared => exact hOkV
            | «mut» => cases hC1.2
          | «mut» =>
            cases reqMut with
            | shared => exact refValid_shared_of_mut hOkV hNotFmt
            | «mut» => exact hOkV
    | refsValid sv ty m =>
      cases sv <;> (dsimp only at hP; try cases hP.1)
      rename_i k
      cases m with
      | store _ _ _ _ => dsimp only at hP; cases hP.1
      | entry =>
        dsimp only at hP
        cases hGet : Trusted.MirSemantics.getElem? argTys k with
        | none => rw [hGet] at hP; cases hP.1
        | some ty' =>
          rw [hGet] at hP
          have hEq := MirTy.beq_iff.mp hP.1
          subst hEq
          let ⟨v, hGetV, hRefV⟩ := refsValidInMemList_getElem hRefs hGet
          exact ⟨base, v, rfl, by rw [SymValV2.evalFrom_arg, hGetV], hRefV⟩
    | readable m ptr pt =>
      cases m with
      | store _ _ _ _ => dsimp only at hP; cases hP.1
      | entry =>
        cases ptr <;> (dsimp only at hP; try cases hP.1)
        rename_i k
        cases hGet : Trusted.MirSemantics.getElem? argTys k with
        | none => rw [hGet] at hP; cases hP.1
        | some aTy =>
          rw [hGet] at hP
          cases aTy <;> try cases hP.1
          rename_i rm pt'
          have hC := (Bool.and_eq_true _ _).mp hP.1
          have hPtEq := MirTy.beq_iff.mp hC.1
          subst hPtEq
          let ⟨vA, hGetA, hChkA⟩ := checkArgsMatchV2_getElem hMatch hGet
          let ⟨vR, hGetR, hRefR⟩ := refsValidInMemList_getElem hRefs hGet
          rw [hGetA] at hGetR; cases hGetR
          have hIsPtr : ∃ pv, vA = .ptr pv := by
            cases pt' with
            | array _ _ => let ⟨pv, hpv, _⟩ := checkValV2_ref_array_inv hChkA; exact ⟨pv, hpv⟩
            | struct_ _ _ => let ⟨pv, hpv, _⟩ := checkValV2_ref_struct_inv hChkA; exact ⟨pv, hpv⟩
            | _ => cases hC.2
          let ⟨pv, hPv⟩ := hIsPtr
          subst hPv
          let ⟨v, hRead, _⟩ := refValid_simplePointee_read hC.2 hRefR
          exact ⟨base, pv, v, rfl, by rw [SymValV2.evalFrom_arg, hGetA], hRead⟩
    | _ => dsimp only at hP; cases hP.1

/-! ## 5. Leaf-to-`CallSummaryV2` Lifter & Frame Helpers -/

/-- Replace the return continuation metadata on a frame. -/
abbrev setRetMeta (dst : Option Place) (t : Option BasicBlockId) (fr : FrameState) : FrameState :=
  { fr with retDst? := dst, retTarget? := t }

def stmtIsCleanV2 : StatementKind → Bool
  | .nop | .storageLive _ | .storageDead _ | .assign _ _ | .placeMention _ => true
  | _ => false

def termIsCleanLeafV2 : TerminatorKind → Bool
  | .goto _ | .switchInt _ _ | .assert _ _ _ _ _
  | .coreCall _ _ _ _ _ | .sysrootCall _ _ _ _ _ | .return_ => true
  | _ => false

def bodyIsCleanLeafV2 (body : Body) : Bool :=
  body.basicBlocks.all fun bb =>
    bb.statements.all stmtIsCleanV2 && termIsCleanLeafV2 bb.terminator

private theorem list_all_getElem {α : Type} {p : α → Bool} {xs : List α} {i : Nat} {x : α}
    (hAll : xs.all p = true) (hGet : Trusted.MirSemantics.getElem? xs i = some x) :
    p x = true := by
  induction xs generalizing i with
  | nil => cases hGet
  | cons a ar ih =>
    have hP := (Bool.and_eq_true _ _).mp hAll
    cases i with
    | zero => cases hGet; exact hP.1
    | succ i' => exact ih hP.2 hGet

private theorem evalStatementV2_clean_lift {body : Body} {fr : FrameState}
    {m : MemoryState} {cm : CallerMemory} {stmt : StatementKind} {s' : State}
    {dst : Option Place} {t : Option BasicBlockId}
    (hClean : stmtIsCleanV2 stmt = true)
    (hStep : evalStatementV2 body fr m cm stmt = .step s') :
    ∃ fr', s' = stateV2 fr' cm s'.mem ∧
      fr'.defId = fr.defId ∧ fr'.sysrootOp? = fr.sysrootOp? ∧
      evalStatementV2 body (setRetMeta dst t fr) m cm stmt =
        .step (stateV2 (setRetMeta dst t fr') cm s'.mem) := by
  cases stmt with
  | nop =>
    cases hStep
    exact ⟨{ fr with stmtIdx := fr.stmtIdx + 1 }, rfl, rfl, rfl, rfl⟩
  | storageLive lid =>
    unfold evalStatementV2 at hStep ⊢
    dsimp only at hStep ⊢
    cases h1 : Trusted.MirSemantics.getElem? body.locals lid with
    | none => rw [h1] at hStep; cases hStep
    | some lty =>
      rw [h1] at hStep
      cases h2 : Trusted.MirSemantics.getElem? fr.locals lid with
      | none => rw [h2] at hStep; cases hStep
      | some old =>
        rw [h2] at hStep; dsimp only at hStep ⊢
        cases h3 : Trusted.MirSemantics.setElem? fr.locals lid (liveUninitSlot lty) with
        | none => rw [h3] at hStep; cases hStep
        | some l1 =>
          rw [h3] at hStep; dsimp only at hStep ⊢
          cases h4 : deallocateLocal m old with
          | error _ => rw [h4] at hStep; cases hStep
          | ok m1 =>
            rw [h4] at hStep; dsimp only at hStep ⊢; cases hStep
            exact ⟨{ fr with stmtIdx := fr.stmtIdx + 1, locals := l1 }, rfl, rfl, rfl, rfl⟩
  | storageDead lid =>
    unfold evalStatementV2 at hStep ⊢
    dsimp only at hStep ⊢
    cases h0 : Nat.beq lid 0 with
    | true => rw [h0] at hStep; cases hStep
    | false =>
      rw [h0, ite_bool_false rfl] at hStep; rw [ite_bool_false rfl]
      cases h1 : Trusted.MirSemantics.getElem? fr.locals lid with
      | none => rw [h1] at hStep; cases hStep
      | some old =>
        rw [h1] at hStep; dsimp only at hStep ⊢
        cases h2 : Trusted.MirSemantics.setElem? fr.locals lid .dead with
        | none => rw [h2] at hStep; cases hStep
        | some l1 =>
          rw [h2] at hStep; dsimp only at hStep ⊢
          cases h3 : deallocateLocal m old with
          | error _ => rw [h3] at hStep; cases hStep
          | ok m1 =>
            rw [h3] at hStep; dsimp only at hStep ⊢; cases hStep
            exact ⟨{ fr with stmtIdx := fr.stmtIdx + 1, locals := l1 }, rfl, rfl, rfl, rfl⟩
  | assign dPlace rv =>
    unfold evalStatementV2 at hStep ⊢
    dsimp only at hStep ⊢
    cases h1 : placeStaticTyV2 body.locals dPlace with
    | none => rw [h1] at hStep; cases hStep
    | some dstTy =>
      rw [h1] at hStep; dsimp only at hStep ⊢
      cases h2 : resolvePlaceDestV2 body.locals fr.locals m dPlace dstTy with
      | error _ => rw [h2] at hStep; cases hStep
      | ok dest =>
        rw [h2] at hStep; dsimp only at hStep ⊢
        cases h3 : evalRvalueV2 body.locals fr.locals m dstTy rv body.vtables with
        | error _ => rw [h3] at hStep; cases hStep
        | ok rvRes =>
          rw [h3] at hStep; dsimp only at hStep ⊢
          cases h4 : writePlaceDestV2 rvRes.2.1 rvRes.2.2 dest dstTy rvRes.1 with
          | error _ => rw [h4] at hStep; cases hStep
          | ok wRes =>
            rw [h4] at hStep; dsimp only at hStep ⊢
            cases h5 : checkAssignCopyHazardV2 body.locals fr.locals m dest dstTy rv with
            | error _ => rw [h5] at hStep; cases hStep
            | ok u =>
              cases u; rw [h5] at hStep; dsimp only at hStep ⊢; cases hStep
              exact ⟨{ fr with stmtIdx := fr.stmtIdx + 1, locals := wRes.1 }, rfl, rfl, rfl, rfl⟩
  | placeMention pl =>
    unfold evalStatementV2 at hStep ⊢
    dsimp only at hStep ⊢
    cases h1 : readPlaceV2 body.locals fr.locals m false pl with
    | error _ => rw [h1] at hStep; cases hStep
    | ok res =>
      rw [h1] at hStep; dsimp only at hStep ⊢
      cases h2 : placeMentionZstDerefV2 pl res.1 with
      | true => rw [h2] at hStep; cases hStep
      | false =>
        rw [h2, ite_bool_false rfl] at hStep; rw [ite_bool_false rfl]; cases hStep
        exact ⟨{ fr with stmtIdx := fr.stmtIdx + 1 }, rfl, rfl, rfl, rfl⟩
  | _ => cases hClean

private theorem step_eq_match_except {α : Type} {e : Except FaultKind α}
    {f : α → StepResult State TerminalOut} {s' : State}
    (h : (match e with | .error k => StepResult.fault k | .ok x => f x) = .step s') :
    ∃ x, e = .ok x ∧ f x = .step s' := by
  cases e with
  | error k => cases h
  | ok x => exact ⟨x, rfl, h⟩

private theorem evalAssertFailure_ne_step (msg : AssertKind) (ps : PanicStrategy)
    (uw : UnwindAction) (cm : CallerMemory) (hLoc oc : Bool) (s' : State) :
    evalAssertFailure msg ps uw cm hLoc oc ≠ .step s' := by
  intro h
  unfold evalAssertFailure at h
  cases msg with
  | overflow op =>
    cases op <;> cases ps <;> cases hLoc <;> cases oc <;> cases uw <;> cases h
  | _ =>
    cases ps <;> cases hLoc <;> cases oc <;> cases uw <;> cases h

private theorem evalCorePanicAbort_ne_step (ps : PanicStrategy) (uw : UnwindAction)
    (cm : CallerMemory) (hLoc : Bool) (s' : State) :
    evalCorePanicAbort ps uw cm hLoc ≠ .step s' := by
  intro h
  unfold evalCorePanicAbort at h
  cases ps <;> cases hLoc <;> cases uw <;> cases h

private theorem evalTerminatorV2_return_ne_step (body : Body) (bb : BasicBlock)
    (fr : FrameState) (m : MemoryState) (cm : CallerMemory) (ps : PanicStrategy)
    (hLoc oc : Bool) (s' : State) (hT : bb.terminator = .return_) :
    evalTerminatorV2 body bb fr m cm ps hLoc oc ≠ .step s' := by
  intro h
  unfold evalTerminatorV2 at h
  rw [hT] at h
  cases hCl : bb.cleanup with
  | true => rw [hCl] at h; cases h
  | false =>
    rw [hCl, ite_bool_false rfl] at h
    cases hRT : Trusted.MirSemantics.getElem? body.locals 0 with
    | none => rw [hRT] at h; cases h
    | some retTy =>
      rw [hRT] at h; dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h <;> (split at h <;> cases h)

private theorem evalTerminatorV2_clean_lift {body : Body} {bb : BasicBlock} {fr : FrameState}
    {m : MemoryState} {cm : CallerMemory} {ps : PanicStrategy} {hLoc oc : Bool} {s' : State}
    {dst : Option Place} {t : Option BasicBlockId}
    (hClean : termIsCleanLeafV2 bb.terminator = true)
    (hNotRet : bb.terminator ≠ .return_)
    (hStep : evalTerminatorV2 body bb fr m cm ps hLoc oc = .step s') :
    ∃ fr', s' = stateV2 fr' cm s'.mem ∧
      fr'.defId = fr.defId ∧ fr'.sysrootOp? = fr.sysrootOp? ∧
      evalTerminatorV2 body bb (setRetMeta dst t fr) m cm ps hLoc oc =
        .step (stateV2 (setRetMeta dst t fr') cm s'.mem) := by
  unfold evalTerminatorV2 at hStep ⊢
  cases hT : bb.terminator with
  | goto tgt =>
    rw [hT] at hStep; dsimp only at hStep ⊢
    cases hStep
    exact ⟨{ fr with blockIdx := tgt, stmtIdx := 0 }, rfl, rfl, rfl, rfl⟩
  | return_ => exact False.elim (hNotRet hT)
  | switchInt discr tgts =>
    rw [hT] at hStep
    dsimp only at hStep ⊢
    cases h1 : evalPrimitiveOperandV2 body.locals fr.locals m discr with
    | error _ => rw [h1] at hStep; cases hStep
    | ok res =>
      rcases res with ⟨dVal, l1, m1⟩
      rw [h1] at hStep; dsimp only at hStep ⊢
      split at hStep
      · cases hStep
      · rename_i tgt _
        cases hStep
        exact ⟨{ fr with blockIdx := tgt, stmtIdx := 0, locals := l1 }, rfl, rfl, rfl, rfl⟩
  | assert cond exp msg tgt uw =>
    rw [hT] at hStep
    dsimp only at hStep ⊢
    cases h1 : evalPrimitiveOperandV2 body.locals fr.locals m cond with
    | error _ => rw [h1] at hStep; cases hStep
    | ok res =>
      rcases res with ⟨cVal, l1, m1⟩
      rw [h1] at hStep; dsimp only at hStep ⊢
      cases cVal with
      | bool b =>
        dsimp only at hStep ⊢
        cases hB : (b == exp) with
        | true =>
          rw [hB, ite_bool_true rfl] at hStep; rw [ite_bool_true rfl]; cases hStep
          exact ⟨{ fr with blockIdx := tgt, stmtIdx := 0, locals := l1 }, rfl, rfl, rfl, rfl⟩
        | false =>
          rw [hB, ite_bool_false rfl] at hStep
          exact False.elim (evalAssertFailure_ne_step _ _ _ _ _ _ _ hStep)
      | _ => cases hStep
  | coreCall op args dPlace optT uw =>
    rw [hT] at hStep
    cases optT with
    | none =>
      cases op <;> try cases hStep
      dsimp only at hStep
      cases hP : dPlace.projection.isEmpty with
      | false => rw [hP] at hStep; cases hStep
      | true =>
        rw [hP, ite_bool_false (b := !true) rfl] at hStep
        cases hTy : Trusted.MirSemantics.getElem? body.locals dPlace.localId with
        | none => rw [hTy] at hStep; cases hStep
        | some dTy =>
          rw [hTy] at hStep
          cases dTy <;> try cases hStep
          cases hSl : Trusted.MirSemantics.getElem? fr.locals dPlace.localId with
          | none => rw [hSl] at hStep; cases hStep
          | some sl =>
            rw [hSl] at hStep
            cases sl <;> try cases hStep
            all_goals
              cases hA : evalArgOperandsV2 body.locals fr.locals m args with
              | error _ => rw [hA] at hStep; cases hStep
              | ok aRes =>
                rw [hA] at hStep; dsimp only at hStep
                cases hV : validatePanicAbortArgs aRes.2.2 aRes.1 with
                | error _ => rw [hV] at hStep; cases hStep
                | ok u =>
                  cases u; rw [hV] at hStep
                  exact False.elim (evalCorePanicAbort_ne_step _ _ _ _ _ hStep)
    | some tgt =>
      dsimp only at hStep ⊢
      cases hAdm : (!dPlace.projection.isEmpty || !coreCallOperandsAdmittedV2 fr.locals op args dPlace) with
      | true => rw [hAdm] at hStep; cases hStep
      | false =>
        rw [hAdm, ite_bool_false rfl] at hStep; rw [ite_bool_false rfl]
        cases hTy : Trusted.MirSemantics.getElem? body.locals dPlace.localId with
        | none => rw [hTy] at hStep; cases hStep
        | some dstTy =>
          rw [hTy] at hStep; dsimp only at hStep ⊢
          cases hA : evalArgOperandsV2 body.locals fr.locals m args with
          | error _ => rw [hA] at hStep; cases hStep
          | ok aRes =>
            rcases aRes with ⟨tArgs, l1, m1⟩
            rw [hA] at hStep; dsimp only at hStep ⊢
            cases hSl : Trusted.MirSemantics.getElem? l1 dPlace.localId with
            | none => rw [hSl] at hStep; cases hStep
            | some sl =>
              rw [hSl] at hStep
              cases sl with
              | dead => cases hStep
              | immediate _ | indirect _ | partialTuple _ | movedEnumDiscr _ =>
                dsimp only at hStep ⊢
                split at hStep
                · cases hStep
                · exact False.elim (evalCorePanicAbort_ne_step _ _ _ _ _ hStep)
                · rename_i resVal m2 _
                  cases hW : writePlaceV2 body.locals l1 m2 dPlace dstTy resVal with
                  | error _ => rw [hW] at hStep; cases hStep
                  | ok wRes =>
                    rw [hW] at hStep; cases hStep
                    exact ⟨{ fr with blockIdx := tgt, stmtIdx := 0, locals := wRes.1 }, rfl, rfl, rfl, rfl⟩
  | sysrootCall op args dPlace optT uw =>
    rw [hT] at hStep
    cases optT with
    | none => cases hStep
    | some tgt =>
      dsimp only at hStep ⊢
      cases hAdm : (!callTargetAdmitted body bb (sysrootNumBody op) args dPlace (some tgt) uw) with
      | true => rw [hAdm] at hStep; cases hStep
      | false =>
        rw [hAdm, ite_bool_false rfl] at hStep; rw [ite_bool_false rfl]
        cases hA : evalArgOperandsV2 body.locals fr.locals m args with
        | error _ => rw [hA] at hStep; cases hStep
        | ok aRes =>
          rcases aRes with ⟨tArgs, l1, m1⟩
          rw [hA] at hStep; dsimp only at hStep ⊢
          cases tArgs with | nil => cases hStep | cons p1 r1 =>
          cases r1 with | nil => cases hStep | cons p2 r2 =>
          cases r2 with | cons _ _ => cases hStep | nil =>
          dsimp only at hStep ⊢
          cases hB : evalBinOp (sysrootNumBinOp op.kind) p1.2 p2.2 with
          | error _ => rw [hB] at hStep; cases hStep
          | ok resVal =>
            rw [hB] at hStep; dsimp only at hStep ⊢
            cases hW : writePlaceV2 body.locals l1 m1 dPlace (.int op.width op.signed) resVal with
            | error _ => rw [hW] at hStep; cases hStep
            | ok wRes =>
              rw [hW] at hStep; dsimp only at hStep ⊢; cases hStep
              exact ⟨{ fr with blockIdx := tgt, stmtIdx := 0, locals := wRes.1 }, rfl, rfl, rfl, rfl⟩
  | _ => rw [hT] at hClean; cases hClean

theorem evalStepV2_cleanLeaf_lift {p : Program} {body : Body} {fr : FrameState}
    {m : MemoryState} {cm : CallerMemory} {s' : State}
    {dst : Option Place} {t : Option BasicBlockId} {stack : List FrameState}
    (hBody : activeFrameBody p fr = some body)
    (hClean : bodyIsCleanLeafV2 body = true)
    (hStep : evalStepV2 p (stateV2 fr cm m) = .step s') :
    ∃ fr', s' = stateV2 fr' cm s'.mem ∧
      fr'.defId = fr.defId ∧ fr'.sysrootOp? = fr.sysrootOp? ∧
      evalStepV2 p (mkStateV2 (setRetMeta dst t fr :: stack) cm m) =
        .step (mkStateV2 (setRetMeta dst t fr' :: stack) cm s'.mem) := by
  unfold bodyIsCleanLeafV2 at hClean
  have hBody' : activeFrameBody p (setRetMeta dst t fr) = some body := hBody
  unfold evalStepV2 at hStep ⊢
  dsimp only at hStep ⊢
  rw [hBody] at hStep; rw [hBody']
  dsimp only at hStep ⊢
  cases hBB : Trusted.MirSemantics.getElem? body.basicBlocks fr.blockIdx with
  | none => rw [hBB] at hStep; cases hStep
  | some bb =>
    rw [hBB] at hStep
    dsimp only at hStep ⊢
    have hBBAll := list_all_getElem hClean hBB
    have hBBClean := (Bool.and_eq_true _ _).mp hBBAll
    cases hSt : Trusted.MirSemantics.getElem? bb.statements fr.stmtIdx with
    | some stmt =>
      rw [hSt] at hStep
      dsimp only [attachCallers] at hStep ⊢
      have hSClean := list_all_getElem hBBClean.1 hSt
      let ⟨fr', hS', hDef, hSys, hLift⟩ :=
        evalStatementV2_clean_lift (dst := dst) (t := t) hSClean hStep
      refine ⟨fr', hS', hDef, hSys, ?_⟩
      rw [hLift]
      exact attachCallers_step stack (stateV2 (setRetMeta dst t fr') cm s'.mem)
    | none =>
      rw [hSt] at hStep
      dsimp only at hStep ⊢
      cases hEnd : Nat.beq fr.stmtIdx bb.statements.length with
      | false => rw [hEnd] at hStep; cases hStep
      | true =>
        rw [hEnd, ite_bool_true rfl] at hStep; rw [ite_bool_true rfl]
        cases hTerm : bb.terminator with
        | call _ _ _ _ _ | callNe _ _ _ _ _ | callVia _ _ _ _ _ _ | vtableCall _ _ _ _ _ _ =>
          rw [hTerm] at hBBClean; cases hBBClean.2
        | return_ =>
          rw [hTerm] at hStep
          exact False.elim (evalTerminatorV2_return_ne_step body bb fr m cm p.panicStrategy
            p.hasLocalPanicHandler p.overflowChecks s' hTerm hStep)
        | _ =>
          rw [hTerm] at hStep
          dsimp only [attachCallers] at hStep
          have hNotRet : bb.terminator ≠ .return_ := by rw [hTerm]; intro h; cases h
          have hTermStep : evalTerminatorV2 body bb fr m cm p.panicStrategy
              p.hasLocalPanicHandler p.overflowChecks = .step s' := hStep
          let ⟨fr', hS', hDef, hSys, hLift⟩ :=
            evalTerminatorV2_clean_lift (dst := dst) (t := t) hBBClean.2 hNotRet hTermStep
          refine ⟨fr', hS', hDef, hSys, ?_⟩
          rw [hLift]
          exact attachCallers_step stack (stateV2 (setRetMeta dst t fr') cm s'.mem)

/-- Lift a single-frame `wpReachV2` proof of any clean leaf body onto an
arbitrary caller frame stack `stack` with return metadata `(dst, t)`. -/
theorem wpReachV2_lift_callee {p : Program} {callee : DefId} {body : Body}
    {dst : Place} {t : BasicBlockId} {stack : List FrameState}
    {stop : State → Prop} {cm : CallerMemory}
    (hBody : Trusted.MirSemantics.getElem? p.bodies callee = some body)
    (hClean : bodyIsCleanLeafV2 body = true) :
    ∀ {fuel : Nat} {fr : FrameState} {m : MemoryState},
      fr.defId = callee →
      fr.sysrootOp? = none →
      wpReachV2 p stop fuel (stateV2 fr cm m) →
      wpReachV2 p
        (fun s => ∃ frEnd mEnd,
          s = mkStateV2 (setRetMeta (some dst) (some t) frEnd :: stack) cm mEnd ∧
          frEnd.defId = callee ∧ frEnd.sysrootOp? = none ∧
          stop (stateV2 frEnd cm mEnd))
        fuel (mkStateV2 (setRetMeta (some dst) (some t) fr :: stack) cm m)
  | 0, fr, m, hDef, hSys, hWp =>
    wpUntilV2_stop ⟨fr, m, rfl, hDef, hSys, hWp⟩
  | fuel + 1, fr, m, hDef, hSys, hWp => by
    have hE : execUntilV2 p stop (fun _ => False) (fun _ => False) (fuel + 1) (stateV2 fr cm m) :=
      wpUntilV2_iff_execUntilV2.mp hWp
    cases hE with
    | inl hStop =>
      exact wpUntilV2_stop ⟨fr, m, rfl, hDef, hSys, hStop⟩
    | inr hStepWp =>
      cases hEv : evalStepV2 p (stateV2 fr cm m) with
      | done _ => rw [hEv] at hStepWp; exact False.elim hStepWp
      | fault _ => rw [hEv] at hStepWp; exact False.elim hStepWp
      | step s' =>
        rw [hEv] at hStepWp
        have hAct : activeFrameBody p fr = some body := by
          unfold activeFrameBody; rw [hSys, hDef]; exact hBody
        let ⟨fr', hS', hDef', hSys', hLift⟩ :=
          evalStepV2_cleanLeaf_lift (dst := some dst) (t := some t) (stack := stack)
            hAct hClean hEv
        rw [hS'] at hStepWp
        exact wpUntilV2_step_eq hLift
          (wpReachV2_lift_callee hBody hClean (hDef'.trans hDef) (hSys'.trans hSys)
            (wpUntilV2_of_execUntilV2 hStepWp))

/-- Every slot produced by `SymSlotV2.concretizeFrom` is non-`.indirect`, so
`deallocateLocal` is a no-op on it. -/
theorem deallocateLocal_of_symSlot {args : List Val} {base : MemoryState}
    {sl : SymSlotV2} {csl : LocalSlot} {m : MemoryState}
    (h : sl.concretizeFrom args base = some csl) :
    deallocateLocal m csl = .ok m := by
  cases sl with
  | dead => cases h; rfl
  | uninit ty =>
    cases h
    cases ty with
    | unit => rfl
    | enum ety =>
      unfold liveUninitSlot; dsimp only
      cases isZstEnumTy ety <;> rfl
    | _ => rfl
  | val sv =>
    dsimp only [SymSlotV2.concretizeFrom] at h
    cases hEv : sv.evalFrom args base with
    | none => rw [hEv] at h; cases h
    | some v => rw [hEv] at h; cases h; rfl
  | partialTuple fs =>
    dsimp only [SymSlotV2.concretizeFrom] at h
    cases hP : concretizeOptSymValsV2From args base fs with
    | none => rw [hP] at h; cases h
    | some cfs => rw [hP] at h; cases h; rfl

private theorem deallocateFrameLocalsV2_of_listMapOpt {args : List Val} {base : MemoryState}
    {m : MemoryState} :
    ∀ {xs : List SymSlotV2} {ls : List LocalSlot},
      Anneal.MirSymExec.V2.listMapOpt (SymSlotV2.concretizeFrom args base) xs = some ls →
      deallocateFrameLocalsV2 m ls = .ok m
  | [], ls, h => by cases h; rfl
  | x :: xr, ls, h => by
    have hCons : Anneal.MirSymExec.V2.listMapOpt (SymSlotV2.concretizeFrom args base) (x :: xr) =
        match x.concretizeFrom args base with
        | none => none
        | some csl =>
          match Anneal.MirSymExec.V2.listMapOpt (SymSlotV2.concretizeFrom args base) xr with
          | none => none
          | some rest => some (csl :: rest) := by
      dsimp only [Anneal.MirSymExec.V2.listMapOpt, List.foldr]
      cases x.concretizeFrom args base with
      | none => rfl
      | some csl =>
        cases hXr : Anneal.MirSymExec.V2.listMapOpt (SymSlotV2.concretizeFrom args base) xr with
        | none => dsimp only [Anneal.MirSymExec.V2.listMapOpt] at hXr; rw [hXr]
        | some rest => dsimp only [Anneal.MirSymExec.V2.listMapOpt] at hXr; rw [hXr]
    rw [hCons] at h
    cases hX : x.concretizeFrom args base with
    | none => rw [hX] at h; cases h
    | some csl =>
      rw [hX] at h
      cases hR : Anneal.MirSymExec.V2.listMapOpt (SymSlotV2.concretizeFrom args base) xr with
      | none => rw [hR] at h; cases h
      | some rest =>
        rw [hR] at h; cases h
        unfold deallocateFrameLocalsV2
        rw [deallocateLocal_of_symSlot hX]
        exact deallocateFrameLocalsV2_of_listMapOpt hR

/-- `deallocateFrameLocalsV2` is a no-op on any frame locals concretized from
a `BinTree SymSlotV2`. -/
theorem deallocateFrameLocalsV2_of_concretize {args : List Val} {base : MemoryState}
    {t : BinTree SymSlotV2} {ls : List LocalSlot} {m : MemoryState}
    (hConc : concretizeLocalsV2From args base t = some ls) :
    deallocateFrameLocalsV2 m ls = .ok m := by
  unfold concretizeLocalsV2From at hConc
  rw [binTreeToListMapOpt_eq_listMapOpt] at hConc
  exact deallocateFrameLocalsV2_of_listMapOpt hConc

theorem listMapOpt_symSlot_cons {args : List Val} {base : MemoryState}
    (x : SymSlotV2) (xs : List SymSlotV2) (y : LocalSlot) (ys : List LocalSlot)
    (hx : x.concretizeFrom args base = some y)
    (hxs : Anneal.MirSymExec.V2.listMapOpt (SymSlotV2.concretizeFrom args base) xs = some ys) :
    Anneal.MirSymExec.V2.listMapOpt (SymSlotV2.concretizeFrom args base) (x :: xs) = some (y :: ys) := by
  have hCons : Anneal.MirSymExec.V2.listMapOpt (SymSlotV2.concretizeFrom args base) (x :: xs) =
      match x.concretizeFrom args base with
      | none => none
      | some csl =>
        match Anneal.MirSymExec.V2.listMapOpt (SymSlotV2.concretizeFrom args base) xs with
        | none => none
        | some rest => some (csl :: rest) := by
    dsimp only [Anneal.MirSymExec.V2.listMapOpt, List.foldr]
    cases x.concretizeFrom args base with
    | none => rfl
    | some csl =>
      cases hR : Anneal.MirSymExec.V2.listMapOpt (SymSlotV2.concretizeFrom args base) xs with
      | none => dsimp only [Anneal.MirSymExec.V2.listMapOpt] at hR; rw [hR]
      | some rest => dsimp only [Anneal.MirSymExec.V2.listMapOpt] at hR; rw [hR]
  rw [hCons, hx, hxs]

theorem listMapOpt_symSlot_replicate_dead (args : List Val) (base : MemoryState) :
    ∀ n : Nat,
      Anneal.MirSymExec.V2.listMapOpt (SymSlotV2.concretizeFrom args base) (List.replicate n .dead) =
        some (List.replicate n .dead)
  | 0 => rfl
  | k + 1 =>
    listMapOpt_symSlot_cons .dead (List.replicate k .dead) .dead (List.replicate k .dead)
      rfl (listMapOpt_symSlot_replicate_dead args base k)

/-- Write `val` into an immediate local slot with empty projection. -/
theorem writePlaceV2_imm_ok {bodyLocals : List MirTy} {locals locals1 : List LocalSlot}
    {mem : MemoryState} {lid : LocalId} {dstTy : MirTy} {val : Val} {optOld : Option Val}
    (hChk : checkValV2 val dstTy = true)
    (hSlot : Trusted.MirSemantics.getElem? locals lid = some (.immediate optOld))
    (hSet : setElem? locals lid (.immediate (some val)) = some locals1) :
    writePlaceV2 bodyLocals locals mem ⟨lid, []⟩ dstTy val = .ok (locals1, mem) := by
  unfold writePlaceV2 resolvePlaceDestV2 writePlaceDestV2
  dsimp only
  rw [ite_bool_false (b := !checkValV2 val dstTy) (by rw [hChk]; rfl), hSlot, hSet]

/-- Build `BodyVerifiedV2` directly from a total-correctness witness. -/
theorem bodyVerifiedV2_of_wf {p : Program} {defId : DefId} {body : Body}
    {safetyPre : Query → Prop}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 p body = true)
    (hWf : ∀ q : Query, ValidEntryArgsV2 body q →
      WellFormedV2 (entryProgForBody p defId) q) :
    BodyVerifiedV2 p defId body safetyPre :=
  ⟨hBody, hAdm, fun q hV _ => hWf q hV⟩

/-! ## 6. Reusable Symbolic Expression Evaluation Lemmas -/

theorem eval_projIndex_bytesVal {args : List Val} {base : MemoryState}
    {sv : SymValV2} {bs : List UInt8} {len idx : Nat}
    (hEv : sv.evalFrom args base = some (bytesVal bs))
    (hLen : bs.length = len) (hIdx : idx < len) :
    (SymValV2.projIndex len idx sv).evalFrom args base =
      some (byteVal (listGetD bs idx 0)) := by
  rw [SymValV2.evalFrom_projIndex, hEv]
  dsimp only [valProjIndex?, bytesVal]
  rw [list_length_map, hLen, Nat.beq_refl]
  clear hEv
  induction bs generalizing len idx with
  | nil => cases hLen; exact False.elim (Nat.not_lt_zero _ hIdx)
  | cons b br ih =>
    cases len with
    | zero => cases hLen
    | succ l' =>
      cases idx with
      | zero => rfl
      | succ i' => exact ih (Nat.succ.inj hLen) (Nat.lt_of_succ_lt_succ hIdx)

theorem eval_projIndex_stateVal {args : List Val} {base : MemoryState}
    {sv : SymValV2} {ws : List UInt64} {len idx : Nat}
    (hEv : sv.evalFrom args base = some (stateVal ws))
    (hLen : ws.length = len) (hIdx : idx < len) :
    (SymValV2.projIndex len idx sv).evalFrom args base =
      some (u64Val (listGetD ws idx 0)) := by
  rw [SymValV2.evalFrom_projIndex, hEv]
  dsimp only [valProjIndex?, stateVal]
  rw [list_length_map, hLen, Nat.beq_refl]
  clear hEv
  induction ws generalizing len idx with
  | nil => cases hLen; exact False.elim (Nat.not_lt_zero _ hIdx)
  | cons w wr ih =>
    cases len with
    | zero => cases hLen
    | succ l' =>
      cases idx with
      | zero => rfl
      | succ i' => exact ih (Nat.succ.inj hLen) (Nat.lt_of_succ_lt_succ hIdx)

theorem eval_load_entry_arg {args : List Val} {base : MemoryState}
    {k : Nat} {pt : MirTy} {pv : PtrVal} {v : Val}
    (hArg : Trusted.MirSemantics.getElem? args k = some (.ptr pv))
    (hRead : readMemPtrV2 base pt pv = .ok v) :
    (SymValV2.load .entry (.arg k) pt).evalFrom args base = some v := by
  rw [SymValV2.evalFrom_load]
  dsimp only [SymMemV2.evalFrom, symTermEvalPack]
  rw [SymValV2.evalFrom_arg, hArg]
  dsimp only [valLoadMem?]
  rw [hRead]

theorem eval_u8_shr {args : List Val} {base : MemoryState}
    {sv : SymValV2} {b : UInt8} {shift : Nat}
    (hEv : sv.evalFrom args base = some (byteVal b))
    (hShift : shift < 8) :
    (SymValV2.binOp .shr sv (.conc (.scalar ⟨.i32, true, BitVec.ofNat 128 shift⟩))).evalFrom args base =
      some (byteVal (UInt8.ofNat (b.toNat / Nat.pow 2 shift))) := by
  rw [SymValV2.evalFrom_binOp, hEv, SymValV2.evalFrom_conc]
  dsimp only [valBinOp?, byteVal]
  have hBLt : b.toNat < 256 := u8_toNat_lt b
  have h128B : b.toNat < Nat.pow 2 128 := Nat.lt_trans hBLt (by decide)
  have h128S : shift < Nat.pow 2 128 := Nat.lt_trans hShift (by decide)
  have hN : (BitVec.ofNat 128 b.toNat).toNat < intWidthModulus .i8 := by
    rw [bv_toNat_ofNat_of_lt h128B]; exact hBLt
  have hS : (BitVec.ofNat 128 shift).toNat < intWidthHalfModulus .i32 := by
    rw [bv_toNat_ofNat_of_lt h128S]; exact Nat.lt_trans hShift (by decide)
  rw [evalBinOp_shr_unsigned_signed_rhs_eq .i8 .i32 hN hS]
  dsimp only
  rw [bv_toNat_ofNat_of_lt h128B, bv_toNat_ofNat_of_lt h128S]
  have hModS : Nat.mod shift IntWidth.i8.bitWidth = shift := Nat.mod_eq_of_lt hShift
  have hSr : Nat.shiftRight b.toNat shift = b.toNat / Nat.pow 2 shift :=
    Nat.shiftRight_eq_div_pow b.toNat shift
  rw [hModS, hSr, uint8_ofNat_toNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hBLt)]

theorem eval_u8_and_mask {args : List Val} {base : MemoryState}
    {sv : SymValV2} {b : UInt8} (k : Nat)
    (hEv : sv.evalFrom args base = some (byteVal b))
    (hK : Nat.pow 2 k < 256) :
    (SymValV2.binOp .bitAnd sv (.conc (.scalar ⟨.i8, false, BitVec.ofNat 128 (Nat.pow 2 k - 1)⟩))).evalFrom args base =
      some (byteVal (UInt8.ofNat (b.toNat % Nat.pow 2 k))) := by
  rw [SymValV2.evalFrom_binOp, hEv, SymValV2.evalFrom_conc]
  dsimp only [valBinOp?, byteVal]
  have hBLt : b.toNat < 256 := u8_toNat_lt b
  have h128B : b.toNat < Nat.pow 2 128 := Nat.lt_trans hBLt (by decide)
  have hMLt : Nat.pow 2 k - 1 < 256 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hK
  have h128M : Nat.pow 2 k - 1 < Nat.pow 2 128 := Nat.lt_trans hMLt (by decide)
  have hN : (BitVec.ofNat 128 b.toNat).toNat < intWidthModulus .i8 := by
    rw [bv_toNat_ofNat_of_lt h128B]; exact hBLt
  have hM : (BitVec.ofNat 128 (Nat.pow 2 k - 1)).toNat < intWidthModulus .i8 := by
    rw [bv_toNat_ofNat_of_lt h128M]; exact hMLt
  rw [evalBinOp_bitAnd_eq .i8 false _ _ hN hM]
  dsimp only
  rw [bv_toNat_ofNat_of_lt h128B, bv_toNat_ofNat_of_lt h128M]
  have hLand : Nat.land b.toNat (Nat.pow 2 k - 1) = b.toNat % Nat.pow 2 k :=
    Nat.and_two_pow_sub_one_eq_mod b.toNat k
  rw [hLand]
  have hModLt : b.toNat % Nat.pow 2 k < 256 := Nat.lt_trans (Nat.mod_lt _ (Nat.pow_pos (by decide))) hK
  have h128R : b.toNat % Nat.pow 2 k < Nat.pow 2 128 := Nat.lt_trans hModLt (by decide)
  rw [truncateBits_of_toNat_lt (by rw [bv_toNat_ofNat_of_lt h128R]; exact hModLt),
      uint8_ofNat_toNat, Nat.mod_eq_of_lt hModLt]

theorem eval_u8_cast_usize {args : List Val} {base : MemoryState}
    {sv : SymValV2} {b : UInt8}
    (hEv : sv.evalFrom args base = some (byteVal b)) :
    (SymValV2.intCast tyUsize sv).evalFrom args base = some (usizeVal b.toNat) := by
  rw [SymValV2.evalFrom_intCast, hEv]
  dsimp only [valIntCast?, byteVal, usizeVal]
  rw [evalIntToIntCast_unsigned .i8 .isize false _]
  dsimp only
  have hBLt : b.toNat < 256 := u8_toNat_lt b
  have h128B : b.toNat < Nat.pow 2 128 := Nat.lt_trans hBLt (by decide)
  rw [bv_toNat_ofNat_of_lt h128B]
  have h1 : intWidthModulus .i8 = 256 := rfl
  have h2 : intWidthModulus .isize = Nat.pow 2 64 := rfl
  rw [h1, h2]
  change some (Val.scalar ⟨.isize, false, BitVec.ofNat 128 (b.toNat % 256 % Nat.pow 2 64)⟩) = _
  rw [Nat.mod_eq_of_lt hBLt, Nat.mod_eq_of_lt (Nat.lt_trans hBLt (by decide))]

theorem eval_u8_xor {args : List Val} {base : MemoryState}
    {s1 s2 : SymValV2} {a b : UInt8}
    (h1 : s1.evalFrom args base = some (byteVal a))
    (h2 : s2.evalFrom args base = some (byteVal b)) :
    (SymValV2.binOp .bitXor s1 s2).evalFrom args base = some (byteVal (a ^^^ b)) := by
  rw [SymValV2.evalFrom_binOp, h1, h2]
  dsimp only [valBinOp?, byteVal]
  have hA128 : a.toNat < Nat.pow 2 128 := Nat.lt_trans (u8_toNat_lt a) (by decide)
  have hB128 : b.toNat < Nat.pow 2 128 := Nat.lt_trans (u8_toNat_lt b) (by decide)
  have hA : (BitVec.ofNat 128 a.toNat).toNat < intWidthModulus .i8 := by
    rw [bv_toNat_ofNat_of_lt hA128]; exact u8_toNat_lt a
  have hB : (BitVec.ofNat 128 b.toNat).toNat < intWidthModulus .i8 := by
    rw [bv_toNat_ofNat_of_lt hB128]; exact u8_toNat_lt b
  rw [evalBinOp_bitXor_eq .i8 false _ _ hA hB]
  dsimp only
  rw [bv_toNat_ofNat_of_lt hA128, bv_toNat_ofNat_of_lt hB128]
  have hXorEq : (a ^^^ b).toNat = Nat.xor a.toNat b.toNat := BitVec.toNat_xor a.toBitVec b.toBitVec
  have hR128 : (a ^^^ b).toNat < Nat.pow 2 128 := Nat.lt_trans (u8_toNat_lt (a ^^^ b)) (by decide)
  rw [← hXorEq, truncateBits_of_toNat_lt (by rw [bv_toNat_ofNat_of_lt hR128]; exact u8_toNat_lt (a ^^^ b))]

theorem eval_u8_or {args : List Val} {base : MemoryState}
    {s1 s2 : SymValV2} {a b : UInt8}
    (h1 : s1.evalFrom args base = some (byteVal a))
    (h2 : s2.evalFrom args base = some (byteVal b)) :
    (SymValV2.binOp .bitOr s1 s2).evalFrom args base = some (byteVal (a ||| b)) := by
  rw [SymValV2.evalFrom_binOp, h1, h2]
  dsimp only [valBinOp?, byteVal]
  have hA128 : a.toNat < Nat.pow 2 128 := Nat.lt_trans (u8_toNat_lt a) (by decide)
  have hB128 : b.toNat < Nat.pow 2 128 := Nat.lt_trans (u8_toNat_lt b) (by decide)
  have hA : (BitVec.ofNat 128 a.toNat).toNat < intWidthModulus .i8 := by
    rw [bv_toNat_ofNat_of_lt hA128]; exact u8_toNat_lt a
  have hB : (BitVec.ofNat 128 b.toNat).toNat < intWidthModulus .i8 := by
    rw [bv_toNat_ofNat_of_lt hB128]; exact u8_toNat_lt b
  rw [evalBinOp_bitOr_eq .i8 false _ _ hA hB]
  dsimp only
  rw [bv_toNat_ofNat_of_lt hA128, bv_toNat_ofNat_of_lt hB128]
  have hOrEq : (a ||| b).toNat = Nat.lor a.toNat b.toNat := BitVec.toNat_or a.toBitVec b.toBitVec
  have hR128 : (a ||| b).toNat < Nat.pow 2 128 := Nat.lt_trans (u8_toNat_lt (a ||| b)) (by decide)
  rw [← hOrEq, truncateBits_of_toNat_lt (by rw [bv_toNat_ofNat_of_lt hR128]; exact u8_toNat_lt (a ||| b))]

theorem eval_usize_shl {args : List Val} {base : MemoryState}
    {sv : SymValV2} {n shift : Nat}
    (hEv : sv.evalFrom args base = some (usizeVal n))
    (hLt : n < Nat.pow 2 64) (hShift : shift < 64)
    (hResLt : n * Nat.pow 2 shift < Nat.pow 2 64) :
    (SymValV2.binOp .shl sv (.conc (.scalar ⟨.i32, true, BitVec.ofNat 128 shift⟩))).evalFrom args base =
      some (usizeVal (n * Nat.pow 2 shift)) := by
  rw [SymValV2.evalFrom_binOp, hEv, SymValV2.evalFrom_conc]
  dsimp only [valBinOp?, usizeVal]
  have h128N : n < Nat.pow 2 128 := Nat.lt_trans hLt (by decide)
  have h128S : shift < Nat.pow 2 128 := Nat.lt_trans hShift (by decide)
  have hN : (BitVec.ofNat 128 n).toNat < intWidthModulus .isize := by
    rw [bv_toNat_ofNat_of_lt h128N]; exact hLt
  have hS : (BitVec.ofNat 128 shift).toNat < intWidthHalfModulus .i32 := by
    rw [bv_toNat_ofNat_of_lt h128S]; exact Nat.lt_trans hShift (by decide)
  rw [evalBinOp_shl_unsigned_signed_rhs_eq .isize .i32 hN hS]
  dsimp only
  rw [bv_toNat_ofNat_of_lt h128N, bv_toNat_ofNat_of_lt h128S]
  have hModS : Nat.mod shift IntWidth.isize.bitWidth = shift := Nat.mod_eq_of_lt hShift
  have hSl : Nat.shiftLeft n shift = n * Nat.pow 2 shift := Nat.shiftLeft_eq n shift
  rw [hModS, hSl]
  have hModR : Nat.mod (n * Nat.pow 2 shift) (intWidthModulus .isize) = n * Nat.pow 2 shift :=
    Nat.mod_eq_of_lt hResLt
  rw [hModR]

theorem eval_usize_shr {args : List Val} {base : MemoryState}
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
  have hSr : Nat.shiftRight n shift = n / Nat.pow 2 shift := Nat.shiftRight_eq_div_pow n shift
  rw [hModS, hSr]

theorem eval_usize_and_mask {args : List Val} {base : MemoryState}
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
  have hModLt : n % Nat.pow 2 k < Nat.pow 2 64 := Nat.lt_trans (Nat.mod_lt n (Nat.pow_pos (by decide))) hPowLt
  rw [truncateBits_of_toNat_lt (by rw [bv_toNat_ofNat_of_lt (Nat.lt_trans hModLt (by decide))]; exact hModLt)]

theorem eval_usize_or {args : List Val} {base : MemoryState}
    {s1 s2 : SymValV2} {a b : Nat}
    (h1 : s1.evalFrom args base = some (usizeVal a))
    (h2 : s2.evalFrom args base = some (usizeVal b))
    (hA : a < Nat.pow 2 64) (hB : b < Nat.pow 2 64)
    (hRes : Nat.lor a b < Nat.pow 2 64) :
    (SymValV2.binOp .bitOr s1 s2).evalFrom args base = some (usizeVal (Nat.lor a b)) := by
  rw [SymValV2.evalFrom_binOp, h1, h2]
  dsimp only [valBinOp?, usizeVal]
  have hA128 : a < Nat.pow 2 128 := Nat.lt_trans hA (by decide)
  have hB128 : b < Nat.pow 2 128 := Nat.lt_trans hB (by decide)
  have hAL : (BitVec.ofNat 128 a).toNat < intWidthModulus .isize := by rw [bv_toNat_ofNat_of_lt hA128]; exact hA
  have hBL : (BitVec.ofNat 128 b).toNat < intWidthModulus .isize := by rw [bv_toNat_ofNat_of_lt hB128]; exact hB
  rw [evalBinOp_bitOr_eq .isize false _ _ hAL hBL]
  dsimp only
  rw [bv_toNat_ofNat_of_lt hA128, bv_toNat_ofNat_of_lt hB128]
  rw [truncateBits_of_toNat_lt (by rw [bv_toNat_ofNat_of_lt (Nat.lt_trans hRes (by decide))]; exact hRes)]

theorem eval_usize_add {args : List Val} {base : MemoryState}
    {s1 s2 : SymValV2} {a b : Nat}
    (h1 : s1.evalFrom args base = some (usizeVal a))
    (h2 : s2.evalFrom args base = some (usizeVal b))
    (hSum : a + b < Nat.pow 2 64) :
    (SymValV2.binOp .add s1 s2).evalFrom args base = some (usizeVal (a + b)) := by
  rw [SymValV2.evalFrom_binOp, h1, h2]
  dsimp only [valBinOp?, usizeVal]
  have hA : a < Nat.pow 2 64 := Nat.lt_of_le_of_lt (Nat.le_add_right a b) hSum
  have hB : b < Nat.pow 2 64 := Nat.lt_of_le_of_lt (Nat.le_add_left b a) hSum
  have hA128 : a < Nat.pow 2 128 := Nat.lt_trans hA (by decide)
  have hB128 : b < Nat.pow 2 128 := Nat.lt_trans hB (by decide)
  have hAL : (BitVec.ofNat 128 a).toNat < intWidthModulus .isize := by rw [bv_toNat_ofNat_of_lt hA128]; exact hA
  have hBL : (BitVec.ofNat 128 b).toNat < intWidthModulus .isize := by rw [bv_toNat_ofNat_of_lt hB128]; exact hB
  rw [evalBinOp_add_unsigned_eq .isize hAL hBL]
  dsimp only
  rw [bv_toNat_ofNat_of_lt hA128, bv_toNat_ofNat_of_lt hB128]
  have hMod : Nat.mod (a + b) (intWidthModulus .isize) = a + b := Nat.mod_eq_of_lt hSum
  rw [hMod]

theorem eval_u64_xor {args : List Val} {base : MemoryState}
    {s1 s2 : SymValV2} {a b : UInt64}
    (h1 : s1.evalFrom args base = some (u64Val a))
    (h2 : s2.evalFrom args base = some (u64Val b)) :
    (SymValV2.binOp .bitXor s1 s2).evalFrom args base = some (u64Val (a ^^^ b)) := by
  rw [SymValV2.evalFrom_binOp, h1, h2]
  dsimp only [valBinOp?, u64Val]
  have hA128 : a.toNat < Nat.pow 2 128 := Nat.lt_trans (u64_toNat_lt a) (by decide)
  have hB128 : b.toNat < Nat.pow 2 128 := Nat.lt_trans (u64_toNat_lt b) (by decide)
  have hA : (BitVec.ofNat 128 a.toNat).toNat < intWidthModulus .i64 := by
    rw [bv_toNat_ofNat_of_lt hA128]; exact u64_toNat_lt a
  have hB : (BitVec.ofNat 128 b.toNat).toNat < intWidthModulus .i64 := by
    rw [bv_toNat_ofNat_of_lt hB128]; exact u64_toNat_lt b
  rw [evalBinOp_bitXor_eq .i64 false _ _ hA hB]
  dsimp only
  rw [bv_toNat_ofNat_of_lt hA128, bv_toNat_ofNat_of_lt hB128]
  have hXorEq : (a ^^^ b).toNat = Nat.xor a.toNat b.toNat := BitVec.toNat_xor a.toBitVec b.toBitVec
  have hR128 : (a ^^^ b).toNat < Nat.pow 2 128 := Nat.lt_trans (u64_toNat_lt (a ^^^ b)) (by decide)
  rw [← hXorEq, truncateBits_of_toNat_lt (by rw [bv_toNat_ofNat_of_lt hR128]; exact u64_toNat_lt (a ^^^ b))]

theorem eval_u64_or {args : List Val} {base : MemoryState}
    {s1 s2 : SymValV2} {a b : UInt64}
    (h1 : s1.evalFrom args base = some (u64Val a))
    (h2 : s2.evalFrom args base = some (u64Val b)) :
    (SymValV2.binOp .bitOr s1 s2).evalFrom args base = some (u64Val (a ||| b)) := by
  rw [SymValV2.evalFrom_binOp, h1, h2]
  dsimp only [valBinOp?, u64Val]
  have hA128 : a.toNat < Nat.pow 2 128 := Nat.lt_trans (u64_toNat_lt a) (by decide)
  have hB128 : b.toNat < Nat.pow 2 128 := Nat.lt_trans (u64_toNat_lt b) (by decide)
  have hA : (BitVec.ofNat 128 a.toNat).toNat < intWidthModulus .i64 := by
    rw [bv_toNat_ofNat_of_lt hA128]; exact u64_toNat_lt a
  have hB : (BitVec.ofNat 128 b.toNat).toNat < intWidthModulus .i64 := by
    rw [bv_toNat_ofNat_of_lt hB128]; exact u64_toNat_lt b
  rw [evalBinOp_bitOr_eq .i64 false _ _ hA hB]
  dsimp only
  rw [bv_toNat_ofNat_of_lt hA128, bv_toNat_ofNat_of_lt hB128]
  have hOrEq : (a ||| b).toNat = Nat.lor a.toNat b.toNat := BitVec.toNat_or a.toBitVec b.toBitVec
  have hR128 : (a ||| b).toNat < Nat.pow 2 128 := Nat.lt_trans (u64_toNat_lt (a ||| b)) (by decide)
  rw [← hOrEq, truncateBits_of_toNat_lt (by rw [bv_toNat_ofNat_of_lt hR128]; exact u64_toNat_lt (a ||| b))]

theorem eval_u64_and {args : List Val} {base : MemoryState}
    {s1 s2 : SymValV2} {a b : UInt64}
    (h1 : s1.evalFrom args base = some (u64Val a))
    (h2 : s2.evalFrom args base = some (u64Val b)) :
    (SymValV2.binOp .bitAnd s1 s2).evalFrom args base = some (u64Val (a &&& b)) := by
  rw [SymValV2.evalFrom_binOp, h1, h2]
  dsimp only [valBinOp?, u64Val]
  have hA128 : a.toNat < Nat.pow 2 128 := Nat.lt_trans (u64_toNat_lt a) (by decide)
  have hB128 : b.toNat < Nat.pow 2 128 := Nat.lt_trans (u64_toNat_lt b) (by decide)
  have hA : (BitVec.ofNat 128 a.toNat).toNat < intWidthModulus .i64 := by
    rw [bv_toNat_ofNat_of_lt hA128]; exact u64_toNat_lt a
  have hB : (BitVec.ofNat 128 b.toNat).toNat < intWidthModulus .i64 := by
    rw [bv_toNat_ofNat_of_lt hB128]; exact u64_toNat_lt b
  rw [evalBinOp_bitAnd_eq .i64 false _ _ hA hB]
  dsimp only
  rw [bv_toNat_ofNat_of_lt hA128, bv_toNat_ofNat_of_lt hB128]
  have hAndEq : (a &&& b).toNat = Nat.land a.toNat b.toNat := BitVec.toNat_and a.toBitVec b.toBitVec
  have hR128 : (a &&& b).toNat < Nat.pow 2 128 := Nat.lt_trans (u64_toNat_lt (a &&& b)) (by decide)
  rw [← hAndEq, truncateBits_of_toNat_lt (by rw [bv_toNat_ofNat_of_lt hR128]; exact u64_toNat_lt (a &&& b))]

theorem eval_u64_shl {args : List Val} {base : MemoryState}
    {sv : SymValV2} {x : UInt64} {shift : Nat}
    (hEv : sv.evalFrom args base = some (u64Val x))
    (hShift : shift < 64) :
    (SymValV2.binOp .shl sv (.conc (.scalar ⟨.i32, true, BitVec.ofNat 128 shift⟩))).evalFrom args base =
      some (u64Val (x <<< UInt64.ofNat shift)) := by
  rw [SymValV2.evalFrom_binOp, hEv, SymValV2.evalFrom_conc]
  dsimp only [valBinOp?, u64Val]
  have hX128 : x.toNat < Nat.pow 2 128 := Nat.lt_trans (u64_toNat_lt x) (by decide)
  have hS128 : shift < Nat.pow 2 128 := Nat.lt_trans hShift (by decide)
  have hX : (BitVec.ofNat 128 x.toNat).toNat < intWidthModulus .i64 := by
    rw [bv_toNat_ofNat_of_lt hX128]; exact u64_toNat_lt x
  have hS : (BitVec.ofNat 128 shift).toNat < intWidthHalfModulus .i32 := by
    rw [bv_toNat_ofNat_of_lt hS128]; exact Nat.lt_trans hShift (by decide)
  rw [evalBinOp_shl_unsigned_signed_rhs_eq .i64 .i32 hX hS]
  dsimp only
  rw [bv_toNat_ofNat_of_lt hX128, bv_toNat_ofNat_of_lt hS128]
  have hModS : Nat.mod shift IntWidth.i64.bitWidth = shift := Nat.mod_eq_of_lt hShift
  rw [hModS]
  apply congrArg some; apply congrArg Val.scalar; apply congrArg (ScalarVal.mk .i64 false)
  apply bitVec_eq_of_toNat_eq
  have hR128 : (x <<< UInt64.ofNat shift).toNat < Nat.pow 2 128 :=
    Nat.lt_trans (u64_toNat_lt _) (by decide)
  have hL128 : Nat.mod (Nat.shiftLeft x.toNat shift) (intWidthModulus .i64) < Nat.pow 2 128 :=
    Nat.lt_trans (Nat.mod_lt _ (intWidth_modulus_pos .i64)) (by decide)
  rw [bv_toNat_ofNat_of_lt hL128, bv_toNat_ofNat_of_lt hR128]
  have hSl : Nat.shiftLeft x.toNat shift = x.toNat * Nat.pow 2 shift := Nat.shiftLeft_eq x.toNat shift
  have hMod64 : intWidthModulus .i64 = Nat.pow 2 64 := rfl
  rw [hSl, hMod64]
  change (x.toNat * Nat.pow 2 shift) % Nat.pow 2 64 = (x <<< UInt64.ofNat shift).toNat
  have hShl : (x <<< UInt64.ofNat shift).toNat = (x.toNat * Nat.pow 2 shift) % Nat.pow 2 64 := by
    change (x.toBitVec <<< (UInt64.ofNat shift % 64).toNat).toNat = _
    have hSMod : (UInt64.ofNat shift % 64).toNat = shift := by
      change (shift % Nat.pow 2 64) % 64 = shift
      rw [Nat.mod_eq_of_lt (Nat.lt_trans hShift (by decide)), Nat.mod_eq_of_lt hShift]
    rw [hSMod, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rfl
  rw [hShl]

theorem eval_u64_shr {args : List Val} {base : MemoryState}
    {sv : SymValV2} {x : UInt64} {shift : Nat}
    (hEv : sv.evalFrom args base = some (u64Val x))
    (hShift : shift < 64) :
    (SymValV2.binOp .shr sv (.conc (.scalar ⟨.i32, true, BitVec.ofNat 128 shift⟩))).evalFrom args base =
      some (u64Val (x >>> UInt64.ofNat shift)) := by
  rw [SymValV2.evalFrom_binOp, hEv, SymValV2.evalFrom_conc]
  dsimp only [valBinOp?, u64Val]
  have hX128 : x.toNat < Nat.pow 2 128 := Nat.lt_trans (u64_toNat_lt x) (by decide)
  have hS128 : shift < Nat.pow 2 128 := Nat.lt_trans hShift (by decide)
  have hX : (BitVec.ofNat 128 x.toNat).toNat < intWidthModulus .i64 := by
    rw [bv_toNat_ofNat_of_lt hX128]; exact u64_toNat_lt x
  have hS : (BitVec.ofNat 128 shift).toNat < intWidthHalfModulus .i32 := by
    rw [bv_toNat_ofNat_of_lt hS128]; exact Nat.lt_trans hShift (by decide)
  rw [evalBinOp_shr_unsigned_signed_rhs_eq .i64 .i32 hX hS]
  dsimp only
  rw [bv_toNat_ofNat_of_lt hX128, bv_toNat_ofNat_of_lt hS128]
  have hModS : Nat.mod shift IntWidth.i64.bitWidth = shift := Nat.mod_eq_of_lt hShift
  rw [hModS]
  have hShr : (x >>> UInt64.ofNat shift).toNat = Nat.shiftRight x.toNat shift := by
    change (x.toBitVec >>> (UInt64.ofNat shift % 64).toNat).toNat = _
    have hSMod : (UInt64.ofNat shift % 64).toNat = shift := by
      change (shift % Nat.pow 2 64) % 64 = shift
      rw [Nat.mod_eq_of_lt (Nat.lt_trans hShift (by decide)), Nat.mod_eq_of_lt hShift]
    rw [hSMod, BitVec.toNat_ushiftRight]
    rfl
  rw [← hShr]

theorem eval_u64_not {args : List Val} {base : MemoryState}
    {sv : SymValV2} {x : UInt64}
    (hEv : sv.evalFrom args base = some (u64Val x)) :
    (SymValV2.unOp .not sv).evalFrom args base = some (u64Val (~~~ x)) := by
  rw [SymValV2.evalFrom_unOp, hEv]
  dsimp only [valUnOp?, u64Val, evalUnOp]
  rw [truncateScalar_unsigned_eq]
  apply congrArg some; apply congrArg Val.scalar; apply congrArg (ScalarVal.mk .i64 false)
  apply bitVec_eq_of_toNat_eq
  have hX128 : x.toNat < Nat.pow 2 128 := Nat.lt_trans (u64_toNat_lt x) (by decide)
  have hNotEq : (~~~ x).toNat = Nat.pow 2 64 - 1 - x.toNat := by
    change (~~~ x.toBitVec).toNat = Nat.pow 2 64 - 1 - x.toBitVec.toNat
    exact BitVec.toNat_not
  have hR128 : (~~~ x).toNat < Nat.pow 2 128 := Nat.lt_trans (u64_toNat_lt (~~~ x)) (by decide)
  have hDec : decodeScalar ⟨.i64, false, BitVec.ofNat 128 x.toNat⟩ = Int.ofNat x.toNat := by
    unfold decodeScalar
    dsimp only
    rw [toNat_truncateBits, bv_toNat_ofNat_of_lt hX128]
    exact congrArg Int.ofNat (Nat.mod_eq_of_lt (u64_toNat_lt x))
  rw [hDec]
  change (truncateBits .i64 (bvOfInt 128 (Int.negSucc x.toNat))).toNat =
    (BitVec.ofNat 128 (~~~ x).toNat).toNat
  rw [truncateBits_bvOfInt_negSucc_toNat, bv_toNat_ofNat_of_lt hR128, hNotEq]
  have hMod64 : intWidthModulus .i64 = Nat.pow 2 64 := rfl
  have hModX : Nat.mod x.toNat (Nat.pow 2 64) = x.toNat := Nat.mod_eq_of_lt (u64_toNat_lt x)
  rw [hMod64, hModX]
  have hXLt := u64_toNat_lt x
  omega

theorem eval_u64_rotl {args : List Val} {base : MemoryState}
    {sv : SymValV2} {x : UInt64} {n : Nat}
    (hEv : sv.evalFrom args base = some (u64Val x))
    (hPos : 0 < n) (hLt : n < 64) :
    (SymValV2.binOp .bitOr
      (.binOp .shl sv (.conc (.scalar ⟨.i32, true, BitVec.ofNat 128 n⟩)))
      (.binOp .shr sv (.conc (.scalar ⟨.i32, true, BitVec.ofNat 128 (64 - n)⟩)))).evalFrom args base =
      some (u64Val (specRot64 x n)) := by
  have hNe0 : (n == 0) = false := by cases n with | zero => cases hPos | succ _ => rfl
  dsimp only [specRot64]; rw [hNe0]
  exact eval_u64_or (eval_u64_shl hEv hLt) (eval_u64_shr hEv (by omega))

/-! ## 7. Memory Framing, Caller-Memory Extraction, and Store-Read Roundtrips -/

theorem replaceAllocation_map_allocId (a' : Allocation) :
    ∀ xs : List Allocation, (replaceAllocation a' xs).map Allocation.allocId = xs.map Allocation.allocId
  | [] => rfl
  | x :: rest => by
    unfold replaceAllocation
    cases hEq : Nat.beq x.allocId a'.allocId with
    | true =>
      rw [ite_bool_true rfl]
      dsimp only [List.map]
      rw [Nat.eq_of_beq_eq_true hEq]
    | false =>
      rw [ite_bool_false rfl]
      dsimp only [List.map]
      rw [replaceAllocation_map_allocId a' rest]

private def allocIdsDistinct : List AllocId → List AllocId → Prop
  | _, [] => True
  | seen, id :: rest => natNotElem id seen = true ∧ allocIdsDistinct (id :: seen) rest

private theorem allocIdsDistinct_of_valid :
    ∀ (xs : List Allocation) (seen : List AllocId),
      allocIdsValid seen xs = true → allocIdsDistinct seen (xs.map Allocation.allocId)
  | [], _, _ => trivial
  | x :: rest, seen, hValid => by
    unfold allocIdsValid at hValid
    have hTail : allocIdsValid (x.allocId :: seen) rest = true := bool_and_right hValid
    have hNotElem : natNotElem x.allocId seen = true :=
      bool_and_right (bool_and_left (bool_and_left (bool_and_left hValid)))
    exact ⟨hNotElem, allocIdsDistinct_of_valid rest (x.allocId :: seen) hTail⟩

private theorem findAllocation_of_not_in_pref (id : AllocId) :
    ∀ (pref rest : List Allocation),
      (∀ z, z ∈ pref.map Allocation.allocId → z ≠ id) →
      findAllocation id (pref ++ rest) = findAllocation id rest
  | [], _, _ => rfl
  | x :: xs, rest, hNe => by
    change (if Nat.beq x.allocId id then some x else findAllocation id (xs ++ rest)) =
      findAllocation id rest
    have hXNe : Nat.beq x.allocId id = false := by
      cases h : Nat.beq x.allocId id with
      | false => rfl
      | true => exact False.elim (hNe x.allocId (.head _) (Nat.eq_of_beq_eq_true h))
    rw [hXNe, ite_bool_false rfl]
    exact findAllocation_of_not_in_pref id xs rest (fun z hz => hNe z (.tail _ hz))

private theorem natNotElem_implies_ne :
    ∀ (seen : List AllocId) (id z : AllocId),
      natNotElem id seen = true → z ∈ seen → z ≠ id
  | [], _, _, _, hz => by cases hz
  | s :: ss, id, z, hNe, hz => by
    unfold natNotElem at hNe
    have hP := (Bool.and_eq_true _ _).mp hNe
    cases hz with
    | head =>
      intro hEq; subst hEq
      rw [Nat.beq_refl] at hP; cases hP.1
    | tail _ hz' =>
      exact natNotElem_implies_ne ss id z hP.2 hz'

private theorem map_append_local {α β : Type} (f : α → β) :
    ∀ xs ys : List α, (xs ++ ys).map f = xs.map f ++ ys.map f
  | [], _ => rfl
  | x :: xs, ys => congrArg (List.cons (f x)) (map_append_local f xs ys)

private theorem mem_append_or {α : Type} {z : α} :
    ∀ {xs ys : List α}, z ∈ xs ++ ys → z ∈ xs ∨ z ∈ ys
  | [], _, h => Or.inr h
  | _ :: _, _, .head _ => Or.inl (.head _)
  | _ :: _, _, .tail _ h =>
    match mem_append_or h with
    | Or.inl hl => Or.inl (.tail _ hl)
    | Or.inr hr => Or.inr hr

private theorem length_map_local {α β : Type} (f : α → β) :
    ∀ xs : List α, (xs.map f).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (length_map_local f xs)

private theorem findAllocation_of_distinct :
    ∀ (pref ys : List Allocation) (seen : List AllocId),
      (∀ z, z ∈ pref.map Allocation.allocId → z ∈ seen) →
      allocIdsDistinct seen (ys.map Allocation.allocId) →
      ∀ b, b ∈ ys → findAllocation b.allocId (pref ++ ys) = some b
  | _, [], _, _, _, _, hb => by cases hb
  | pref, y :: ys, seen, hPrefSub, hDist, b, hb => by
    have hNe := hDist.1
    cases hb with
    | head =>
      rw [findAllocation_of_not_in_pref y.allocId pref (y :: ys)
            (fun z hz => natNotElem_implies_ne seen y.allocId z hNe (hPrefSub z hz))]
      unfold findAllocation; rw [Nat.beq_refl]; rfl
    | tail _ hb' =>
      have hApp : pref ++ (y :: ys) = (pref ++ [y]) ++ ys := by
        rw [List.append_assoc]; rfl
      rw [hApp]
      refine findAllocation_of_distinct (pref ++ [y]) ys (y.allocId :: seen) ?_ hDist.2 b hb'
      intro z hz
      rw [map_append_local] at hz
      cases mem_append_or hz with
      | inl hz1 => exact .tail _ (hPrefSub z hz1)
      | inr hz2 =>
        dsimp only [List.map] at hz2
        cases hz2 with
        | head => exact .head _
        | tail _ hEmpty => cases hEmpty

private theorem extractCallerAllocations_of_sameIds (m : MemoryState) :
    ∀ (xs ys : List Allocation),
      ys.map Allocation.allocId = xs.map Allocation.allocId →
      (∀ b, b ∈ ys → findAllocation b.allocId m.allocations = some b) →
      extractCallerAllocations m xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, hIds, _ => by cases hIds
  | _ :: _, [], hIds, _ => by cases hIds
  | x :: xs, y :: ys, hIds, hFind => by
    dsimp only [List.map] at hIds
    injection hIds with hIdEq hTailEq
    change (findAllocation x.allocId m.allocations).getD x ::
        extractCallerAllocations m xs = y :: ys
    rw [← hIdEq, hFind y (.head _)]
    dsimp only [Option.getD]
    rw [extractCallerAllocations_of_sameIds m xs ys hTailEq (fun b hb => hFind b (.tail _ hb))]

/-- Whenever `m.allocations` has the exact same sequence of `allocId`s as a valid
`CallerMemory` `cm` (e.g. after any sequence of `writeBytes` / `storeIndirectV2`
calls), `extractCallerMemory cm m` returns `⟨m.allocations⟩` verbatim. -/
theorem extractCallerMemory_of_same_allocIds {cm : CallerMemory} {m : MemoryState}
    (hCM : validCallerMemory cm = true)
    (hIds : m.allocations.map Allocation.allocId = cm.allocations.map Allocation.allocId) :
    extractCallerMemory cm m = ⟨m.allocations⟩ := by
  have hDist : allocIdsDistinct [] (m.allocations.map Allocation.allocId) := by
    rw [hIds]; exact allocIdsDistinct_of_valid cm.allocations [] hCM
  have hFind : ∀ b, b ∈ m.allocations → findAllocation b.allocId m.allocations = some b :=
    findAllocation_of_distinct [] m.allocations [] (fun _ h => by cases h) hDist
  unfold extractCallerMemory
  exact congrArg CallerMemory.mk
    (extractCallerAllocations_of_sameIds m cm.allocations m.allocations hIds hFind)

theorem untouchedOutside_refl (cm : CallerMemory) (aid lo hi : Nat) :
    untouchedOutside cm cm aid lo hi := by
  intro a0 hF
  exact ⟨fun _ _ => rfl, a0, hF, rfl, rfl, fun _ _ _ => rfl⟩

theorem untouchedOutside_trans {cm0 cm1 cm2 : CallerMemory} {aid lo hi : Nat}
    (h01 : untouchedOutside cm0 cm1 aid lo hi)
    (h12 : untouchedOutside cm1 cm2 aid lo hi) :
    untouchedOutside cm0 cm2 aid lo hi := by
  intro a0 hF0
  let ⟨hOther01, a1, hF1, hLive01, hLen01, hBytes01⟩ := h01 a0 hF0
  let ⟨hOther12, a2, hF2, hLive12, hLen12, hBytes12⟩ := h12 a1 hF1
  refine ⟨fun id hNe => by rw [hOther12 id hNe, hOther01 id hNe],
          a2, hF2, hLive12.trans hLive01, hLen12.trans hLen01, ?_⟩
  intro idx hIdx hOut
  rw [hBytes12 idx (by rw [hLen01]; exact hIdx) hOut, hBytes01 idx hIdx hOut]

private theorem drop_nil_local {α : Type} : ∀ n : Nat, ([] : List α).drop n = []
  | 0 => rfl
  | _ + 1 => rfl

private theorem getElem?_eq_of_drop_take_one {α : Type} :
    ∀ (xs ys : List α) (idx : Nat),
      (xs.drop idx).take 1 = (ys.drop idx).take 1 →
      Trusted.MirSemantics.getElem? xs idx = Trusted.MirSemantics.getElem? ys idx
  | [], [], _, _ => rfl
  | [], _ :: _, 0, h => by cases h
  | _ :: _, [], 0, h => by cases h
  | x :: _, y :: _, 0, h => by
    dsimp only [List.drop, List.take] at h
    injection h with hEq _
    rw [hEq]; rfl
  | [], _ :: yr, idx + 1, h => by
    dsimp only [List.drop] at h
    rw [← drop_nil_local idx] at h
    exact getElem?_eq_of_drop_take_one [] yr idx h
  | _ :: xr, [], idx + 1, h => by
    dsimp only [List.drop] at h
    rw [← drop_nil_local idx] at h
    exact getElem?_eq_of_drop_take_one xr [] idx h
  | _ :: xr, _ :: yr, idx + 1, h => by
    dsimp only [List.drop] at h
    exact getElem?_eq_of_drop_take_one xr yr idx h

theorem untouchedOutside_of_writeBytes {m m' : MemoryState} {aid off al lo hi : Nat}
    {bs : List AllocByte}
    (hW : writeBytes m ⟨aid, off⟩ al bs = .ok m')
    (hLo : lo ≤ off) (hHi : off + bs.length ≤ hi) :
    m'.allocations.map Allocation.allocId = m.allocations.map Allocation.allocId ∧
    untouchedOutside ⟨m.allocations⟩ ⟨m'.allocations⟩ aid lo hi := by
  let ⟨a, hFind, _, hCases⟩ := writeBytes_inv hW
  cases hCases with
  | inl hZero =>
    rw [hZero.2]
    exact ⟨rfl, untouchedOutside_refl ⟨m.allocations⟩ aid lo hi⟩
  | inr hNonZero =>
    let ⟨_, _, hInB, _, hM'⟩ := hNonZero
    have hInBLt : off + bs.length ≤ a.bytes.length := by
      unfold isInBounds at hInB
      exact Nat.le_of_ble_eq_true hInB
    let a' : Allocation := { a with
      bytes := a.bytes.take off ++ bs ++ a.bytes.drop (off + bs.length) }
    have hIds : m'.allocations.map Allocation.allocId = m.allocations.map Allocation.allocId := by
      rw [hM']
      exact replaceAllocation_map_allocId a' m.allocations
    refine ⟨hIds, ?_⟩
    intro a0 hF0
    rw [hFind] at hF0; cases hF0
    have hIdEq : a'.allocId = aid := findAllocation_allocId (a := a) hFind
    have hFindSame : findAllocation aid m'.allocations = some a' := by
      rw [hM', ← hIdEq]
      exact findAllocation_replaceAllocation_same m.allocations a a' (by rw [hIdEq]; exact hFind)
    refine ⟨?_, a', hFindSame, rfl, listSplice_length hInBLt, ?_⟩
    · intro id hNe
      rw [hM']
      exact findAllocation_replaceAllocation_ne id a' (by rw [hIdEq]; exact fun h => hNe h.symm) m.allocations
    · intro idx _ hOut
      apply getElem?_eq_of_drop_take_one
      cases hOut with
      | inl hLeft =>
        exact listSplice_read_disjoint_left (sz1 := 1) (by omega) hInBLt
      | inr hRight =>
        exact listSplice_read_disjoint_right (sz1 := 1) (by omega) hInBLt

private theorem take_append_of_len {α : Type} :
    ∀ (xs ys : List α) (n : Nat), xs.length = n → (xs ++ ys).take n = xs
  | [], _, 0, _ => rfl
  | [], _, _ + 1, h => by cases h
  | _ :: _, _, 0, h => by cases h
  | x :: xs, ys, n + 1, h => by
    change x :: (xs ++ ys).take n = x :: xs
    exact congrArg (List.cons x) (take_append_of_len xs ys n (Nat.succ.inj h))

private theorem drop_append_of_len {α : Type} :
    ∀ (xs ys : List α) (n : Nat), xs.length = n → (xs ++ ys).drop n = ys
  | [], _, 0, _ => rfl
  | [], _, _ + 1, h => by cases h
  | _ :: _, _, 0, h => by cases h
  | _ :: xs, ys, n + 1, h =>
    drop_append_of_len xs ys n (Nat.succ.inj h)

theorem encodeValV2_u64List_roundtrip :
    ∀ ws : List UInt64,
      ∃ bs : List AllocByte,
        encodeValListWith (encodeValV2 profileV2TargetEndian tyU64) (ws.map u64Val) = .ok bs ∧
        bs.length = ws.length * 8 ∧
        decodeFixedChunks 8 (decodeValV2 profileV2TargetEndian tyU64) ws.length bs =
          .ok (some (ws.map u64Val))
  | [] => ⟨[], rfl, rfl, rfl⟩
  | w :: rest => by
    let ⟨b1, hE1, hL1, hD1⟩ := decodeValV2_encodeValV2_int (w := .i64) (s := false) (checkValV2_u64Val w)
    let ⟨bR, hER, hLR, hDR⟩ := encodeValV2_u64List_roundtrip rest
    refine ⟨b1 ++ bR, ?_, ?_, ?_⟩
    · unfold encodeValListWith; dsimp only [List.map, tyU64, u64Val]; rw [hE1, hER]
    · rw [List.length_append, hL1, hLR]; dsimp only [List.length, IntWidth.byteSize]; omega
    · dsimp only [List.length, List.map]
      unfold decodeFixedChunks
      rw [take_append_of_len b1 bR 8 hL1, drop_append_of_len b1 bR 8 hL1]
      dsimp only [tyU64, u64Val] at hD1 ⊢
      rw [hD1, hDR]

theorem encodeValV2_stateVal_roundtrip (ws : List UInt64) :
    ∃ bs : List AllocByte,
      encodeValV2 profileV2TargetEndian (.array tyU64 ws.length) (stateVal ws) = .ok bs ∧
      bs.length = ws.length * 8 ∧
      decodeValV2 profileV2TargetEndian (.array tyU64 ws.length) bs = .ok (some (stateVal ws)) := by
  let ⟨bs, hEnc, hLen, hDec⟩ := encodeValV2_u64List_roundtrip ws
  refine ⟨bs, ?_, hLen, ?_⟩
  · unfold encodeValV2
    rw [ite_bool_false (b := !checkValV2 (stateVal ws) (.array tyU64 ws.length))
          (by rw [checkValV2_stateVal ws]; rfl)]
    dsimp only [stateVal]
    rw [ite_bool_false (b := !(layoutOfTyV2 tyU64).isSome || !Nat.beq (ws.map u64Val).length ws.length)
          (by rw [length_map_local, Nat.beq_refl]; rfl)]
    exact hEnc
  · unfold decodeValV2
    have hLay : layoutOfTyV2 tyU64 = some ⟨8, 3⟩ := rfl
    dsimp only [stateVal]
    rw [hLay]; dsimp only
    rw [hLen, Nat.beq_refl, ite_bool_false (by rfl : (!true) = false), hDec]

theorem store_u64Array25_framing {cm : CallerMemory} {sPtr : PtrVal} {aid : AllocId} {a : Allocation}
    {ws : List UInt64}
    (hCM : validCallerMemory cm = true)
    (hLen : ws.length = 25)
    (hAid : sPtr.allocId = some aid)
    (hFind : findAllocation aid cm.allocations = some a)
    (hLive : a.live = true)
    (hMut : a.mutability = .mut)
    (hInB : isInBounds a sPtr.offsetBytes.toNat 200 = true)
    (hAl : isAligned a sPtr.offsetBytes.toNat 3 = true) :
    ∃ (mem1 : MemoryState) (cm1 : CallerMemory),
      storeIndirectV2 (entryMemoryWithCaller cm) (.array tyU64 25)
        ⟨aid, sPtr.offsetBytes.toNat⟩ (stateVal ws) = .ok mem1 ∧
      mem1.allocations.map Allocation.allocId = cm.allocations.map Allocation.allocId ∧
      extractCallerMemory cm mem1 = cm1 ∧
      readState cm1 sPtr = some ws ∧
      untouchedOutside cm cm1 aid sPtr.offsetBytes.toNat (sPtr.offsetBytes.toNat + 200) := by
  let ⟨bs, hEnc, hBsLen, hDec⟩ := encodeValV2_stateVal_roundtrip ws
  rw [hLen] at hEnc hBsLen hDec
  have hBsLen200 : bs.length = 200 := hBsLen
  have hPos : Nat.beq bs.length 0 = false := by rw [hBsLen200]; rfl
  have hW : writeBytes (entryMemoryWithCaller cm) ⟨aid, sPtr.offsetBytes.toNat⟩ 3 bs =
      .ok { entryMemoryWithCaller cm with
        allocations := replaceAllocation
          { a with bytes := a.bytes.take sPtr.offsetBytes.toNat ++ bs ++
            a.bytes.drop (sPtr.offsetBytes.toNat + bs.length) }
          cm.allocations } :=
    writeBytes_nonempty_ok_of_alloc hPos hFind hLive hMut (by rw [hBsLen200]; exact hInB) hAl
  let mem1 : MemoryState := { entryMemoryWithCaller cm with
    allocations := replaceAllocation
      { a with bytes := a.bytes.take sPtr.offsetBytes.toNat ++ bs ++
        a.bytes.drop (sPtr.offsetBytes.toNat + bs.length) }
      cm.allocations }
  have hStore : storeIndirectV2 (entryMemoryWithCaller cm) (.array tyU64 25)
      ⟨aid, sPtr.offsetBytes.toNat⟩ (stateVal ws) = .ok mem1 := by
    unfold storeIndirectV2
    have hLay : layoutOfTyV2 (.array tyU64 25) = some ⟨200, 3⟩ := rfl
    rw [hLay]; dsimp only; rw [hEnc]; dsimp only; exact hW
  let ⟨hIds, hUntouched⟩ := untouchedOutside_of_writeBytes (lo := sPtr.offsetBytes.toNat)
    (hi := sPtr.offsetBytes.toNat + 200) hW (Nat.le_refl _) (by rw [hBsLen200]; exact Nat.le_refl _)
  have hExt : extractCallerMemory cm mem1 = ⟨mem1.allocations⟩ :=
    extractCallerMemory_of_same_allocIds hCM hIds
  refine ⟨mem1, ⟨mem1.allocations⟩, hStore, hIds, hExt, ?_, hUntouched⟩
  have hLoad := loadIndirectV2_storeIndirectV2_same (ty := .array tyU64 25) (lay := ⟨200, 3⟩)
    rfl hEnc hBsLen200 hStore
  rw [hDec] at hLoad
  unfold readState loadPtr
  rw [hAid]; dsimp only
  have hLoadCm : loadIndirectV2 (entryMemoryWithCaller ⟨mem1.allocations⟩) (.array tyU64 25)
      ⟨aid, sPtr.offsetBytes.toNat⟩ = loadIndirectV2 mem1 (.array tyU64 25) ⟨aid, sPtr.offsetBytes.toNat⟩ := rfl
  rw [hLoadCm, hLoad]; dsimp only
  exact extractState?_stateVal ws

/-- Evaluate a `&(*_lid)` or `&mut (*_lid)` reborrow on an immediate reference slot. -/
theorem evalRefRvalueV2_deref_imm {bodyLocals : List MirTy} {locals : List LocalSlot}
    {mem : MemoryState} {dstTy pt : MirTy} {srcMut reqMut : Mutability}
    {lid : LocalId} {v : Val} {vtables : List VTableDesc}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some (.ref srcMut pt))
    (hSlot : Trusted.MirSemantics.getElem? locals lid = some (.immediate (some v)))
    (hMut : (Mutability.beq srcMut .shared && Mutability.beq reqMut .mut) = false)
    (hDst : MirTy.beq dstTy (.ref reqMut pt) = true)
    (hRef : refValidInMemWithVTables vtables mem reqMut pt v = .ok ()) :
    evalRefRvalueV2 bodyLocals locals mem dstTy reqMut ⟨lid, [.deref]⟩ vtables =
      .ok (v, locals, mem) := by
  unfold evalRefRvalueV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only
  rw [ite_bool_false hMut, ite_bool_false (by rw [hDst]; rfl), hRef]

theorem evalRvalueV2_binOp_ok {bodyLocals : List MirTy} {locals locals1 locals2 : List LocalSlot}
    {mem mem1 mem2 : MemoryState} {op : BinOp} {lhs rhs : Operand} {dstTy : MirTy}
    {lVal rVal res : Val} {vtables : List VTableDesc}
    (hL : evalPrimitiveOperandV2 bodyLocals locals mem lhs = .ok (lVal, locals1, mem1))
    (hR : evalPrimitiveOperandV2 bodyLocals locals1 mem1 rhs = .ok (rVal, locals2, mem2))
    (hOp : evalBinOp op lVal rVal = .ok res)
    (hNotOff : op ≠ .offset := by intro h; cases h) :
    evalRvalueV2 bodyLocals locals mem dstTy (.binaryOp op lhs rhs) vtables =
      .ok (res, locals2, mem2) := by
  cases op with
  | offset => exact False.elim (hNotOff rfl)
  | _ => unfold evalRvalueV2; dsimp only; rw [hL]; dsimp only; rw [hR]; dsimp only; rw [hOp]

theorem writePlaceDestV2_local_imm_ok {locals locals2 : List LocalSlot} {mem : MemoryState}
    {lid : LocalId} {dstTy : MirTy} {val : Val} {optOld : Option Val}
    (hChk : checkValV2 val dstTy = true)
    (hSlot : Trusted.MirSemantics.getElem? locals lid = some (.immediate optOld))
    (hSet : setElem? locals lid (.immediate (some val)) = some locals2) :
    writePlaceDestV2 locals mem (.local lid) dstTy val = .ok (locals2, mem) := by
  unfold writePlaceDestV2
  rw [ite_bool_false (b := !checkValV2 val dstTy) (by rw [hChk]; rfl)]
  dsimp only
  rw [hSlot]; dsimp only; rw [hSet]

theorem evalStatementV2_assign_ok {body : Body} {frame : FrameState}
    {mem mem1 mem2 : MemoryState} {cm : CallerMemory} {dst : Place} {rv : Rvalue}
    {dstTy : MirTy} {dest : PlaceDestV2} {val : Val} {locals1 locals2 : List LocalSlot}
    (hTy : placeStaticTyV2 body.locals dst = some dstTy)
    (hRes : resolvePlaceDestV2 body.locals frame.locals mem dst dstTy = .ok dest)
    (hRv : evalRvalueV2 body.locals frame.locals mem dstTy rv body.vtables = .ok (val, locals1, mem1))
    (hWr : writePlaceDestV2 locals1 mem1 dest dstTy val = .ok (locals2, mem2))
    (hHaz : checkAssignCopyHazardV2 body.locals frame.locals mem dest dstTy rv = .ok ()) :
    evalStatementV2 body frame mem cm (.assign dst rv) =
      .step { frames := [{ frame with stmtIdx := frame.stmtIdx + 1, locals := locals2 }],
              callerMem := cm, mem := mem2 } := by
  unfold evalStatementV2; dsimp only
  rw [hTy]; dsimp only; rw [hRes]; dsimp only; rw [hRv]; dsimp only; rw [hWr]; dsimp only; rw [hHaz]

theorem evalRvalueV2_use_ok {bodyLocals : List MirTy} {locals locals1 : List LocalSlot}
    {mem mem1 : MemoryState} {opnd : Operand} {srcTy dstTy : MirTy}
    {val : Val} {vtables : List VTableDesc}
    (hOp : evalOperandToSlotV2 bodyLocals locals mem opnd = .ok (srcTy, some val, locals1, mem1))
    (hEq : MirTy.beq srcTy dstTy = true) :
    evalRvalueV2 bodyLocals locals mem dstTy (.use opnd) vtables = .ok (val, locals1, mem1) := by
  unfold evalRvalueV2; dsimp only; rw [hOp]; dsimp only
  rw [ite_bool_false (b := !MirTy.beq srcTy dstTy) (by rw [hEq]; rfl)]

theorem writePlaceDestV2_deref_ok {locals : List LocalSlot} {mem mem1 : MemoryState}
    {pt dstTy : MirTy} {lay : LayoutData} {pv : PtrVal} {aid : AllocId} {a : Allocation} {val : Val}
    (hChk : checkValV2 val dstTy = true)
    (hAid : pv.allocId = some aid)
    (hFind : findAllocation aid mem.allocations = some a)
    (hLive : a.live = true)
    (hMut : a.mutability = .mut)
    (hStore : storeIndirectV2 mem pt ⟨aid, pv.offsetBytes.toNat⟩ val = .ok mem1) :
    writePlaceDestV2 locals mem (.deref pt lay pv) dstTy val = .ok (locals, mem1) := by
  unfold writePlaceDestV2
  rw [ite_bool_false (b := !checkValV2 val dstTy) (by rw [hChk]; rfl)]
  dsimp only; rw [hAid]; dsimp only; rw [hFind]; dsimp only
  have hGuard : (Nat.blt 0 lay.size && (!a.live || !Mutability.beq a.mutability .mut)) = false := by
    rw [hLive, hMut]; cases Nat.blt 0 lay.size <;> rfl
  rw [ite_bool_false hGuard, hStore]

theorem refAccessSpans_stateVal (ws : List UInt64) :
    refAccessSpans (.array tyU64 ws.length) (stateVal ws) = [] := by
  change refAccessSpansArray tyU64 (ws.map u64Val) = []
  induction ws with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem allocIdsOf_eq_map : ∀ xs : List Allocation, allocIdsOf xs = xs.map Allocation.allocId
  | [] => rfl
  | x :: rest => congrArg (List.cons x.allocId) (allocIdsOf_eq_map rest)

private theorem natNotElem_false_of_mem {id : AllocId} :
    ∀ {xs : List AllocId}, id ∈ xs → natNotElem id xs = false
  | [], h => by cases h
  | x :: rest, h => by
    cases h with
    | head => unfold natNotElem; rw [Nat.beq_refl]; rfl
    | tail _ h' =>
      unfold natNotElem; rw [natNotElem_false_of_mem h']
      cases (!Nat.beq id x) <;> rfl

private theorem calleeLiveAllocations_nil_of_subset (callerIds frameIds : List AllocId) :
    ∀ xs : List Allocation, (∀ a, a ∈ xs → a.allocId ∈ callerIds) →
      calleeLiveAllocations callerIds frameIds xs = []
  | [], _ => rfl
  | a :: rest, hSub => by
    unfold calleeLiveAllocations
    have hNot : natNotElem a.allocId callerIds = false := natNotElem_false_of_mem (hSub a (.head _))
    have hCond : (a.live && Mutability.beq a.mutability .mut &&
        natNotElem a.allocId callerIds && natNotElem a.allocId frameIds) = false := by
      rw [hNot]; cases a.live <;> cases a.mutability <;> cases natNotElem a.allocId frameIds <;> rfl
    rw [ite_bool_false hCond]
    exact calleeLiveAllocations_nil_of_subset callerIds frameIds rest (fun b hb => hSub b (.tail _ hb))

private theorem mem_map_allocId_of_mem :
    ∀ {a : Allocation} {xs : List Allocation}, a ∈ xs → a.allocId ∈ xs.map Allocation.allocId
  | _, [], h => by cases h
  | _, _ :: _, .head _ => .head _
  | _, _ :: _, .tail _ h => .tail _ (mem_map_allocId_of_mem h)

private theorem append_nil_local {α : Type} : ∀ xs : List α, xs ++ [] = xs
  | [] => rfl
  | x :: rest => congrArg (List.cons x) (append_nil_local rest)

theorem extractReturnMemoryV2_of_same_allocIds {cm : CallerMemory} {mem : MemoryState}
    {ls : List LocalSlot}
    (hCM : validCallerMemory cm = true)
    (hIds : mem.allocations.map Allocation.allocId = cm.allocations.map Allocation.allocId) :
    extractReturnMemoryV2 cm mem ls = ⟨mem.allocations⟩ := by
  unfold extractReturnMemoryV2
  rw [extractCallerMemory_of_same_allocIds hCM hIds, allocIdsOf_eq_map]
  have hNil : calleeLiveAllocations (cm.allocations.map Allocation.allocId) (frameLocalAllocIds ls)
      mem.allocations = [] :=
    calleeLiveAllocations_nil_of_subset _ _ mem.allocations (fun a ha => by
      rw [← hIds]; exact mem_map_allocId_of_mem ha)
  rw [hNil]
  exact congrArg CallerMemory.mk (append_nil_local _)

theorem evalStepV2_return_unit_mem {p : Program} {body : Body} {bb : BasicBlock}
    {defId : DefId} {b i : Nat} {ls : List LocalSlot} {cm cm1 : CallerMemory} {mem : MemoryState}
    (hCM : validCallerMemory cm = true)
    (hIds : mem.allocations.map Allocation.allocId = cm.allocations.map Allocation.allocId)
    (hCm1 : cm1 = ⟨mem.allocations⟩)
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hLen : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .return_)
    (hClean : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some .unit)
    (hLs0 : Trusted.MirSemantics.getElem? ls 0 = some (.immediate (some .unit))) :
    evalStepV2 p (stateV2 (frameV2 defId b i ls) cm mem) = .done (.returned ⟨.unit, cm1⟩) := by
  unfold evalStepV2
  dsimp only [stateV2, frameV2, activeFrameBody]
  rw [hBody]; dsimp only; rw [hBB]; dsimp only; rw [hStmt]; dsimp only
  rw [ite_bool_true hLen, hTerm]
  unfold evalTerminatorV2
  dsimp only
  rw [hTerm]; dsimp only
  rw [ite_bool_false hClean, hRetTy]; dsimp only; rw [hLs0]; dsimp only
  rw [ite_bool_false (b := hasEscapingRodataPtr cm mem .unit .unit) rfl]
  rw [ite_bool_false (b := !refsStayInCallerMem cm .unit .unit ||
        !(if !tyHasDynV2 .unit then refsValidInMem mem .unit .unit
          else refsValidInMemWithVTables body.vtables mem .unit .unit) ||
        !spansPairwiseDisjoint (if !tyHasDynV2 .unit then valueAccessSpans mem .unit .unit
          else valueAccessSpansWithVTables body.vtables mem .unit .unit)) rfl]
  rw [extractReturnMemoryV2_of_same_allocIds hCM hIds, hCm1]

theorem int_ofNat_beq (a b : Nat) : (Int.ofNat a == Int.ofNat b) = (a == b) := by
  cases h : (a == b) with
  | true =>
    have hEq : a = b := Nat.eq_of_beq_eq_true h
    subst hEq; exact beq_self_eq_true _
  | false =>
    cases hI : (Int.ofNat a == Int.ofNat b) with
    | false => rfl
    | true =>
      have hEq : Int.ofNat a = Int.ofNat b := beq_iff_eq.mp hI
      have hNEq : a = b := Int.ofNat.inj hEq
      subst hNEq; rw [beq_self_eq_true] at h; cases h

theorem decide_int_ofNat_lt (a b : Nat) :
    decide (Int.ofNat a < Int.ofNat b) = decide (a < b) := by
  change decide ((a : Int) < (b : Int)) = decide (a < b)
  cases h : decide (a < b) with
  | true => exact decide_eq_true (by have := of_decide_eq_true h; omega)
  | false => exact decide_eq_false (by have := of_decide_eq_false h; omega)

theorem decide_int_ofNat_le (a b : Nat) :
    decide (Int.ofNat a ≤ Int.ofNat b) = decide (a ≤ b) := by
  change decide ((a : Int) ≤ (b : Int)) = decide (a ≤ b)
  cases h : decide (a ≤ b) with
  | true => exact decide_eq_true (by have := of_decide_eq_true h; omega)
  | false => exact decide_eq_false (by have := of_decide_eq_false h; omega)

/-- Return `true` iff a symbolic memory term is `.entry` (no writes). -/
noncomputable def symMemIsEntry : SymMemV2 → Bool
  | .entry => true
  | .store _ _ _ _ => false

/-- Single-pass summary of a single-`cutBlock` symbolic execution result so the
Lean kernel and external checkers evaluate `symExecTreeV2` exactly once per body. -/
noncomputable def symCutSummary (obsCheck : List SymObligationV2 → Bool)
    (res : Except SymErrV2 SymTreeV2) :
    Option (BasicBlockId × DefId × BasicBlockId × Nat × Bool × Bool × List SymSlotV2) :=
  match res with
  | .ok (.cutBlock bb fr obs) =>
    some (bb, fr.defId, fr.blockIdx, fr.stmtIdx, symMemIsEntry fr.mem, obsCheck obs,
      Anneal.SccSharding.BinChunkTree.toList fr.locals)
  | _ => none

theorem symCutSummary_sound {obsCheck : List SymObligationV2 → Bool}
    {res : Except SymErrV2 SymTreeV2}
    {bb : BasicBlockId} {defId : DefId} {blk : BasicBlockId} {stmt : Nat}
    {expectedLocals : List SymSlotV2}
    (h : symCutSummary obsCheck res = some (bb, defId, blk, stmt, true, true, expectedLocals)) :
    ∃ fr obs,
      res = .ok (.cutBlock bb fr obs) ∧
      fr.defId = defId ∧ fr.blockIdx = blk ∧ fr.stmtIdx = stmt ∧
      fr.mem = .entry ∧ obsCheck obs = true ∧
      Anneal.SccSharding.BinChunkTree.toList fr.locals = expectedLocals := by
  cases res with
  | error _ => cases h
  | ok t =>
    cases t with
    | cutBlock bb0 fr obs =>
      dsimp only [symCutSummary] at h
      injection h with hP
      have h1 : bb0 = bb := congrArg Prod.fst hP
      have hP2 := congrArg Prod.snd hP
      have h2 : fr.defId = defId := congrArg Prod.fst hP2
      have hP3 := congrArg Prod.snd hP2
      have h3 : fr.blockIdx = blk := congrArg Prod.fst hP3
      have hP4 := congrArg Prod.snd hP3
      have h4 : fr.stmtIdx = stmt := congrArg Prod.fst hP4
      have hP5 := congrArg Prod.snd hP4
      have h5 : symMemIsEntry fr.mem = true := congrArg Prod.fst hP5
      have hP6 := congrArg Prod.snd hP5
      have h6 : obsCheck obs = true := congrArg Prod.fst hP6
      have h7 : Anneal.SccSharding.BinChunkTree.toList fr.locals = expectedLocals := congrArg Prod.snd hP6
      subst h1
      have hMem : fr.mem = .entry := by
        cases hM : fr.mem with
        | entry => rfl
        | store _ _ _ _ => rw [hM] at h5; cases h5
      exact ⟨fr, obs, rfl, h2, h3, h4, hMem, h6, h7⟩
    | _ => cases h

/-- Single-pass summary of a single-`ret` symbolic execution result. -/
noncomputable def symRetSummary (obsCheck : List SymObligationV2 → Bool)
    (res : Except SymErrV2 SymTreeV2) :
    Option (MirTy × SymValV2 × Bool × Bool) :=
  match res with
  | .ok (.ret retTy rv obs mem) =>
    some (retTy, rv, obsCheck obs, symMemIsEntry mem)
  | _ => none

theorem symRetSummary_sound {obsCheck : List SymObligationV2 → Bool}
    {res : Except SymErrV2 SymTreeV2}
    {retTy : MirTy} {rv : SymValV2}
    (h : symRetSummary obsCheck res = some (retTy, rv, true, true)) :
    ∃ obs,
      res = .ok (.ret retTy rv obs .entry) ∧
      obsCheck obs = true := by
  cases res with
  | error _ => cases h
  | ok t =>
    cases t with
    | ret retTy0 rv0 obs mem =>
      dsimp only [symRetSummary] at h
      injection h with hP
      have h1 : retTy0 = retTy := congrArg Prod.fst hP
      have hP2 := congrArg Prod.snd hP
      have h2 : rv0 = rv := congrArg Prod.fst hP2
      have hP3 := congrArg Prod.snd hP2
      have h3 : obsCheck obs = true := congrArg Prod.fst hP3
      have h4 : symMemIsEntry mem = true := congrArg Prod.snd hP3
      subst h1; subst h2
      have hMem : mem = .entry := by
        cases hM : mem with
        | entry => rfl
        | store _ _ _ _ => rw [hM] at h4; cases h4
      subst hMem
      exact ⟨obs, rfl, h3⟩
    | _ => cases h

/-! ## Section 7b: Slice Memory Invariants, Arithmetic, and Disjointness Bridges -/

theorem listSet_length_m {α : Type} :
    ∀ (xs : List α) (i : Nat) (v : α), (Spec.Model.listSet xs i v).length = xs.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: rest, i + 1, v => congrArg Nat.succ (listSet_length_m rest i v)

theorem listGetD_listSet_eq {α : Type} (d : α) :
    ∀ (xs : List α) (i : Nat) (v : α), i < xs.length →
      listGetD (Spec.Model.listSet xs i v) i d = v
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => rfl
  | _ :: rest, i + 1, v, h => listGetD_listSet_eq d rest i v (Nat.lt_of_succ_lt_succ h)

theorem listGetD_listSet_ne {α : Type} (d : α) :
    ∀ (xs : List α) (i j : Nat) (v : α), j ≠ i →
      listGetD (Spec.Model.listSet xs i v) j d = listGetD xs j d
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, _, h => False.elim (h rfl)
  | _ :: _, 0, _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: rest, i + 1, j + 1, v, h =>
      listGetD_listSet_ne d rest i j v (fun heq => h (congrArg Nat.succ heq))

theorem list_eq_of_len_getD {α : Type} (d : α) :
    ∀ (xs ys : List α), xs.length = ys.length →
      (∀ i, i < xs.length → listGetD xs i d = listGetD ys i d) → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | x :: xs, y :: ys, hLen, hGet => by
    have hHead : x = y := hGet 0 (Nat.zero_lt_succ _)
    have hTail : xs = ys :=
      list_eq_of_len_getD d xs ys (Nat.succ.inj hLen)
        (fun i hi => hGet (i + 1) (Nat.succ_lt_succ hi))
    rw [hHead, hTail]

private theorem list_eq_of_len_getElem {α : Type} :
    ∀ (xs ys : List α), xs.length = ys.length →
      (∀ i, i < xs.length → Trusted.MirSemantics.getElem? xs i = Trusted.MirSemantics.getElem? ys i) →
      xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | x :: xs, y :: ys, hLen, hGet => by
    have h0 : some x = some y := hGet 0 (Nat.zero_lt_succ _)
    cases h0
    exact congrArg (List.cons x)
      (list_eq_of_len_getElem xs ys (Nat.succ.inj hLen)
        (fun i hi => hGet (i + 1) (Nat.succ_lt_succ hi)))

private theorem getElem?_take_of_lt {α : Type} :
    ∀ (xs : List α) (n i : Nat), i < n →
      Trusted.MirSemantics.getElem? (xs.take n) i = Trusted.MirSemantics.getElem? xs i
  | [], n, i, _ => by cases n <;> cases i <;> rfl
  | _ :: _, 0, _, hi => by cases hi
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: rest, n + 1, i + 1, hi =>
      getElem?_take_of_lt rest n i (Nat.lt_of_succ_lt_succ hi)

private theorem getElem?_drop_eq {α : Type} :
    ∀ (xs : List α) (k i : Nat),
      Trusted.MirSemantics.getElem? (xs.drop k) i = Trusted.MirSemantics.getElem? xs (k + i)
  | [], 0, _ => rfl
  | [], k + 1, i => by
    have hD : ([] : List α).drop (k + 1) = [] := rfl
    rw [hD]
    have h1 : k + 1 + i = (k + i) + 1 := by omega
    rw [h1]; rfl
  | _ :: _, 0, i => by rw [Nat.zero_add]; rfl
  | _ :: rest, k + 1, i => by
    have h1 : k + 1 + i = (k + i) + 1 := by omega
    rw [h1]
    exact getElem?_drop_eq rest k i

private theorem drop_take_eq_of_getElem {α : Type} {xs ys : List α} {off n : Nat}
    (hLenX : off + n ≤ xs.length) (hLenY : off + n ≤ ys.length)
    (hEq : ∀ i, i < n →
      Trusted.MirSemantics.getElem? xs (off + i) = Trusted.MirSemantics.getElem? ys (off + i)) :
    (xs.drop off).take n = (ys.drop off).take n := by
  have hLX : ((xs.drop off).take n).length = n := list_drop_take_len off n xs hLenX
  have hLY : ((ys.drop off).take n).length = n := list_drop_take_len off n ys hLenY
  apply list_eq_of_len_getElem _ _ (by rw [hLX, hLY])
  intro i hi
  rw [hLX] at hi
  rw [getElem?_take_of_lt _ _ _ hi, getElem?_take_of_lt _ _ _ hi,
      getElem?_drop_eq, getElem?_drop_eq]
  exact hEq i hi

theorem ite_prop_true {α : Type} {p : Prop} [h : Decidable p] (hp : p) {a b : α} :
    (if p then a else b) = a := by
  cases h with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn hp)

theorem ite_prop_false {α : Type} {p : Prop} [h : Decidable p] (hn : ¬ p) {a b : α} :
    (if p then a else b) = b := by
  cases h with
  | isTrue hp => exact False.elim (hn hp)
  | isFalse _ => rfl

private theorem list_drop_drop {α : Type} :
    ∀ (xs : List α) (m n : Nat), (xs.drop m).drop n = xs.drop (m + n)
  | xs, 0, n => by rw [Nat.zero_add]; rfl
  | [], m + 1, n => by
    have h1 : ([] : List α).drop (m + 1) = [] := rfl
    have h2 : ([] : List α).drop n = [] := by cases n <;> rfl
    have h3 : ([] : List α).drop (m + 1 + n) = [] := by
      have : m + 1 + n = (m + n) + 1 := by omega
      rw [this]; rfl
    rw [h1, h2, h3]
  | _ :: rest, m + 1, n => by
    have hEq : m + 1 + n = (m + n) + 1 := by omega
    rw [hEq]
    exact list_drop_drop rest m n

private theorem list_take_drop {α : Type} :
    ∀ (xs : List α) (n m : Nat), (xs.take n).drop m = (xs.drop m).take (n - m)
  | [], n, m => by
    have h1 : ([] : List α).take n = [] := by cases n <;> rfl
    have h2 : ([] : List α).drop m = [] := by cases m <;> rfl
    have h3 : ([] : List α).take (n - m) = [] := by cases n - m <;> rfl
    rw [h1, h2, h3]
  | _ :: _, 0, m => by
    have h1 : ([] : List α).drop m = [] := by cases m <;> rfl
    rw [Nat.zero_sub]; exact h1
  | _ :: _, _ + 1, 0 => by rw [Nat.sub_zero]; rfl
  | _ :: rest, n + 1, m + 1 => by
    rw [Nat.succ_sub_succ]
    exact list_take_drop rest n m

private theorem list_take_take_le {α : Type} :
    ∀ (xs : List α) {m k : Nat}, m ≤ k → (xs.take k).take m = xs.take m
  | [], m, k, _ => by
    have h1 : ([] : List α).take k = [] := by cases k <;> rfl
    have h2 : ([] : List α).take m = [] := by cases m <;> rfl
    rw [h1, h2]
  | _ :: _, 0, _, _ => rfl
  | _ :: _, _ + 1, 0, h => by cases h
  | x :: rest, m + 1, k + 1, h => congrArg (List.cons x) (list_take_take_le rest (Nat.le_of_succ_le_succ h))

private theorem uint8_toUInt64_toNat (x : UInt8) : x.toUInt64.toBitVec.toNat = x.toNat := by
  have hAll : ∀ (hi lo : Fin 16),
      (UInt8.ofNat (16 * hi.val + lo.val)).toUInt64.toBitVec.toNat = 16 * hi.val + lo.val := by
    decide
  have hx := u8_toNat_lt x
  have hEq : x = UInt8.ofNat (16 * (x.toNat / 16) + x.toNat % 16) := by
    apply uint8_eq_of_toNat_eq
    rw [uint8_ofNat_toNat]
    have h1 : 16 * (x.toNat / 16) + x.toNat % 16 = x.toNat := Nat.div_add_mod x.toNat 16
    rw [h1, Nat.mod_eq_of_lt hx]
  have hRes := hAll ⟨x.toNat / 16, by omega⟩ ⟨x.toNat % 16, by omega⟩
  dsimp only at hRes
  have h1 : 16 * (x.toNat / 16) + x.toNat % 16 = x.toNat := Nat.div_add_mod x.toNat 16
  rw [← hEq, h1] at hRes
  exact hRes

private theorem natOfLeBytes_lt_pow2 :
    ∀ (bs : List UInt8), natOfLeBytes bs < Nat.pow 2 (8 * bs.length)
  | [] => by decide
  | b :: rest => by
    have hb : b.toNat < 256 := u8_toNat_lt b
    have hr := natOfLeBytes_lt_pow2 rest
    unfold natOfLeBytes
    have hPow : Nat.pow 2 (8 * (rest.length + 1)) = 256 * Nat.pow 2 (8 * rest.length) := by
      have hE : 8 * (rest.length + 1) = 8 + 8 * rest.length := by omega
      rw [hE, nat_pow_add 2 8 (8 * rest.length)]
    change b.toNat + 256 * natOfLeBytes rest < Nat.pow 2 (8 * (rest.length + 1))
    rw [hPow]; omega

private theorem ite_err_eq_ok {α : Type} {b : Bool} {k : FaultKind} {e : Except FaultKind α} {v : α}
    (h : (if b then .error k else e) = .ok v) : b = false ∧ e = .ok v := by
  cases b with
  | true => cases h
  | false => exact ⟨rfl, h⟩

theorem isSliceAllInit_iff_getElem :
    ∀ bs : List AllocByte,
      isSliceAllInit bs = true ↔
        ∀ i, i < bs.length → ∃ b p, Trusted.MirSemantics.getElem? bs i = some (.init b p)
  | [] =>
    ⟨(fun _ _ h => by cases h), (fun _ => rfl)⟩
  | .uninit :: _ =>
    ⟨(fun h => by cases h),
     (fun h => by
       let ⟨_, _, heq⟩ := h 0 (Nat.zero_lt_succ _)
       cases heq)⟩
  | .init b p :: rest => by
    unfold isSliceAllInit
    constructor
    · intro h i hi
      cases i with
      | zero => exact ⟨b, p, rfl⟩
      | succ j => exact (isSliceAllInit_iff_getElem rest).mp h j (Nat.lt_of_succ_lt_succ hi)
    · intro h
      exact (isSliceAllInit_iff_getElem rest).mpr (fun j hj => h (j + 1) (Nat.succ_lt_succ hj))

theorem initBytes?_of_isSliceAllInit :
    ∀ bs : List AllocByte, isSliceAllInit bs = true →
      ∃ us : List UInt8, us.length = bs.length ∧ initBytes? bs = some us
  | [], _ => ⟨[], rfl, rfl⟩
  | .uninit :: _, h => by cases h
  | .init b _ :: rest, h => by
    let ⟨us, hLen, hInit⟩ := initBytes?_of_isSliceAllInit rest h
    exact ⟨b :: us, congrArg Nat.succ hLen, by unfold initBytes?; rw [hInit]⟩

private theorem list_range_loop_eq :
    ∀ (n : Nat) (acc : List Nat),
      List.range.loop n acc = List.range n ++ acc
  | 0, _ => rfl
  | n + 1, acc => by
    change List.range.loop n (n :: acc) = List.range.loop n [n] ++ acc
    rw [list_range_loop_eq n (n :: acc), list_range_loop_eq n [n]]
    induction List.range n with
    | nil => rfl
    | cons x xs ih => exact congrArg (List.cons x) ih

theorem list_range_succ (n : Nat) : List.range (n + 1) = List.range n ++ [n] :=
  list_range_loop_eq n [n]

theorem listMapOpt_append {α β : Type} (f : α → Option β) :
    ∀ (xs ys : List α) {ux uy : List β},
      Spec.Model.listMapOpt f xs = some ux → Spec.Model.listMapOpt f ys = some uy →
      Spec.Model.listMapOpt f (xs ++ ys) = some (ux ++ uy)
  | [], ys, _, _, hx, hy => by cases hx; exact hy
  | x :: xs, ys, ux, uy, hx, hy => by
    unfold Spec.Model.listMapOpt at hx ⊢
    cases hfx : f x with
    | none => rw [hfx] at hx; cases hx
    | some v =>
      rw [hfx] at hx
      cases hxs : Spec.Model.listMapOpt f xs with
      | none => rw [hxs] at hx; cases hx
      | some vs =>
        rw [hxs] at hx; cases hx
        change (match f x, Spec.Model.listMapOpt f (xs ++ ys) with
          | some y, some ys' => some (y :: ys')
          | _, _ => none) = some (v :: (vs ++ uy))
        rw [hfx, listMapOpt_append f xs ys hxs hy]

theorem listMapOpt_range_getD {α : Type} (d : α) (f : Nat → Option α) :
    ∀ (n : Nat) (xs : List α), xs.length = n →
      (∀ i, i < n → f i = some (listGetD xs i d)) →
      Spec.Model.listMapOpt f (List.range n) = some xs
  | 0, [], _, _ => rfl
  | 0, _ :: _, hLen, _ => by cases hLen
  | n + 1, xs, hLen, hf => by
    have hTakeLen : (xs.take n).length = n := by
      have h := list_drop_take_len 0 n xs (by rw [Nat.zero_add, hLen]; omega)
      exact h
    have hGetTake : ∀ i, i < n → listGetD (xs.take n) i d = listGetD xs i d := by
      intro i hi
      clear hf hLen hTakeLen
      revert n i
      induction xs with
      | nil => intro n i _; cases n <;> cases i <;> rfl
      | cons x rest ih =>
        intro n i hi
        cases n with
        | zero => cases hi
        | succ m =>
          cases i with
          | zero => rfl
          | succ j => exact ih m j (Nat.lt_of_succ_lt_succ hi)
    have hPref := listMapOpt_range_getD d f n (xs.take n) hTakeLen
      (fun i hi => by rw [hGetTake i hi]; exact hf i (Nat.lt_succ_of_lt hi))
    have hLast : Spec.Model.listMapOpt f [n] = some [listGetD xs n d] := by
      unfold Spec.Model.listMapOpt; rw [hf n (Nat.lt_succ_self n)]; rfl
    rw [list_range_succ, listMapOpt_append f _ _ hPref hLast]
    congr 1
    apply list_eq_of_len_getD d _ xs
    · have hAppLen : ∀ (a b : List α), (a ++ b).length = a.length + b.length := by
        intro a b; induction a with
        | nil => exact (Nat.zero_add _).symm
        | cons _ _ ih => change ( _ ++ b).length + 1 = (_ + 1) + b.length; omega
      rw [hAppLen, hTakeLen, hLen]; rfl
    · intro i hi
      have hAppLen : ∀ (a b : List α), (a ++ b).length = a.length + b.length := by
        intro a b; induction a with
        | nil => exact (Nat.zero_add _).symm
        | cons _ _ ih => change (_ ++ b).length + 1 = (_ + 1) + b.length; omega
      rw [hAppLen, hTakeLen] at hi
      dsimp only [List.length] at hi
      have hAppGet : ∀ (a b : List α) (k : Nat),
          listGetD (a ++ b) k d = if k < a.length then listGetD a k d else listGetD b (k - a.length) d := by
        intro a b
        induction a with
        | nil =>
          intro k
          change listGetD b k d = if k < 0 then listGetD [] k d else listGetD b (k - 0) d
          rw [Nat.sub_zero, ite_prop_false (Nat.not_lt_zero k)]
        | cons x rest ih =>
          intro k
          cases k with
          | zero => rfl
          | succ j =>
            change listGetD (rest ++ b) j d = _
            rw [ih j]
            dsimp only [List.length]
            cases hLt : decide (j < rest.length) with
            | true =>
              have hj : j < rest.length := of_decide_eq_true hLt
              rw [ite_prop_true hj, ite_prop_true (Nat.succ_lt_succ hj)]; rfl
            | false =>
              have hj : ¬ j < rest.length := of_decide_eq_false hLt
              rw [ite_prop_false hj, ite_prop_false (by omega : ¬ j + 1 < rest.length + 1),
                  Nat.succ_sub_succ]
      rw [hAppGet, hTakeLen]
      cases hLt : decide (i < n) with
      | true =>
        have hin : i < n := of_decide_eq_true hLt
        rw [ite_prop_true hin, hGetTake i hin]
      | false =>
        have hin : ¬ i < n := of_decide_eq_false hLt
        rw [ite_prop_false hin]
        have hEq : i = n := by omega
        subst hEq; rw [Nat.sub_self]; rfl

theorem untouchedOutside_widen {cm0 cm1 : CallerMemory} {aid lo hi lo' hi' : Nat}
    (hLo : lo ≤ lo') (hHi : hi' ≤ hi)
    (hU : untouchedOutside cm0 cm1 aid lo' hi') :
    untouchedOutside cm0 cm1 aid lo hi := by
  intro a0 hF0
  let ⟨hOther, a1, hF1, hLive, hLen, hBytes⟩ := hU a0 hF0
  exact ⟨hOther, a1, hF1, hLive, hLen, fun idx hIdx hOut =>
    hBytes idx hIdx (by cases hOut with | inl h => exact Or.inl (by omega) | inr h => exact Or.inr (by omega))⟩

/-! ### Symbolic Evaluation Helpers for `u8`, `usize`, `u64`, `sliceLen`, `intFromBytes` -/

theorem eval_u8_eq {args : List Val} {base : MemoryState}
    {s1 s2 : SymValV2} {a b : UInt8}
    (h1 : s1.evalFrom args base = some (byteVal a))
    (h2 : s2.evalFrom args base = some (byteVal b)) :
    (SymValV2.binOp .eq s1 s2).evalFrom args base = some (.bool (a == b)) := by
  rw [SymValV2.evalFrom_binOp, h1, h2]
  dsimp only [valBinOp?, byteVal]
  rw [(evalBinOp_cmp_eq .i8 false _ _).1]
  have hA : decodeScalar ⟨.i8, false, BitVec.ofNat 128 a.toNat⟩ = Int.ofNat a.toNat := by
    unfold decodeScalar; dsimp only
    rw [toNat_truncateBits, bv_toNat_ofNat_of_lt (Nat.lt_trans (u8_toNat_lt a) (by decide))]
    exact congrArg Int.ofNat (Nat.mod_eq_of_lt (u8_toNat_lt a))
  have hB : decodeScalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩ = Int.ofNat b.toNat := by
    unfold decodeScalar; dsimp only
    rw [toNat_truncateBits, bv_toNat_ofNat_of_lt (Nat.lt_trans (u8_toNat_lt b) (by decide))]
    exact congrArg Int.ofNat (Nat.mod_eq_of_lt (u8_toNat_lt b))
  rw [hA, hB, int_ofNat_beq]
  cases h : (a == b) with
  | true =>
    have heq : a = b := beq_iff_eq.mp h
    subst heq; rw [beq_self_eq_true]
  | false =>
    cases hn : (a.toNat == b.toNat) with
    | false => rfl
    | true =>
      have heq : a = b := uint8_eq_of_toNat_eq (Nat.eq_of_beq_eq_true hn)
      subst heq; rw [beq_self_eq_true] at h; cases h

theorem eval_sliceLen {args : List Val} {base : MemoryState}
    {sv : SymValV2} {p : PtrVal} {len : UInt64}
    (hEv : sv.evalFrom args base = some (.slicePtr p len)) :
    (SymValV2.sliceLen sv).evalFrom args base = some (usizeVal len.toNat) := by
  rw [SymValV2.evalFrom_sliceLen, hEv]
  dsimp only [valSliceLen?, usizeVal]
  have hLt : len.toNat < Nat.pow 2 64 := u64_toNat_lt len
  rw [truncateBits_of_toNat_lt (by rw [bv_toNat_ofNat_of_lt (Nat.lt_trans hLt (by decide))]; exact hLt)]

private theorem decodeScalar_usizeVal {n : Nat} (hLt : n < Nat.pow 2 64) :
    decodeScalar ⟨.isize, false, BitVec.ofNat 128 n⟩ = Int.ofNat n := by
  unfold decodeScalar; dsimp only
  rw [toNat_truncateBits, bv_toNat_ofNat_of_lt (Nat.lt_trans hLt (by decide))]
  exact congrArg Int.ofNat (Nat.mod_eq_of_lt hLt)

theorem eval_usize_le {args : List Val} {base : MemoryState}
    {s1 s2 : SymValV2} {a b : Nat}
    (h1 : s1.evalFrom args base = some (usizeVal a))
    (h2 : s2.evalFrom args base = some (usizeVal b))
    (ha : a < Nat.pow 2 64) (hb : b < Nat.pow 2 64) :
    (SymValV2.binOp .le s1 s2).evalFrom args base = some (.bool (decide (a ≤ b))) := by
  rw [SymValV2.evalFrom_binOp, h1, h2]
  dsimp only [valBinOp?, usizeVal]
  rw [(evalBinOp_cmp_eq .isize false _ _).2.2.2.1,
      decodeScalar_usizeVal ha, decodeScalar_usizeVal hb, decide_int_ofNat_le]

theorem eval_usize_lt {args : List Val} {base : MemoryState}
    {s1 s2 : SymValV2} {a b : Nat}
    (h1 : s1.evalFrom args base = some (usizeVal a))
    (h2 : s2.evalFrom args base = some (usizeVal b))
    (ha : a < Nat.pow 2 64) (hb : b < Nat.pow 2 64) :
    (SymValV2.binOp .lt s1 s2).evalFrom args base = some (.bool (decide (a < b))) := by
  rw [SymValV2.evalFrom_binOp, h1, h2]
  dsimp only [valBinOp?, usizeVal]
  rw [(evalBinOp_cmp_eq .isize false _ _).2.2.1,
      decodeScalar_usizeVal ha, decodeScalar_usizeVal hb, decide_int_ofNat_lt]

theorem eval_usize_ge {args : List Val} {base : MemoryState}
    {s1 s2 : SymValV2} {a b : Nat}
    (h1 : s1.evalFrom args base = some (usizeVal a))
    (h2 : s2.evalFrom args base = some (usizeVal b))
    (ha : a < Nat.pow 2 64) (hb : b < Nat.pow 2 64) :
    (SymValV2.binOp .ge s1 s2).evalFrom args base = some (.bool (decide (b ≤ a))) := by
  rw [SymValV2.evalFrom_binOp, h1, h2]
  dsimp only [valBinOp?, usizeVal]
  rw [(evalBinOp_cmp_eq .isize false _ _).2.2.2.2.2,
      decodeScalar_usizeVal ha, decodeScalar_usizeVal hb]
  change some (Val.bool (decide ((a : Int) ≥ (b : Int)))) = some (Val.bool (decide (b ≤ a)))
  cases h : decide (b ≤ a) with
  | true => exact congrArg (some ∘ Val.bool) (decide_eq_true (by have := of_decide_eq_true h; omega))
  | false => exact congrArg (some ∘ Val.bool) (decide_eq_false (by have := of_decide_eq_false h; omega))

theorem eval_usize_eq {args : List Val} {base : MemoryState}
    {s1 s2 : SymValV2} {a b : Nat}
    (h1 : s1.evalFrom args base = some (usizeVal a))
    (h2 : s2.evalFrom args base = some (usizeVal b))
    (ha : a < Nat.pow 2 64) (hb : b < Nat.pow 2 64) :
    (SymValV2.binOp .eq s1 s2).evalFrom args base = some (.bool (a == b)) := by
  rw [SymValV2.evalFrom_binOp, h1, h2]
  dsimp only [valBinOp?, usizeVal]
  rw [(evalBinOp_cmp_eq .isize false _ _).1,
      decodeScalar_usizeVal ha, decodeScalar_usizeVal hb, int_ofNat_beq]

theorem eval_usize_sub {args : List Val} {base : MemoryState}
    {s1 s2 : SymValV2} {a b : Nat}
    (h1 : s1.evalFrom args base = some (usizeVal a))
    (h2 : s2.evalFrom args base = some (usizeVal b))
    (ha : a < Nat.pow 2 64) (hle : b ≤ a) :
    (SymValV2.binOp .sub s1 s2).evalFrom args base = some (usizeVal (a - b)) := by
  rw [SymValV2.evalFrom_binOp, h1, h2]
  dsimp only [valBinOp?, usizeVal]
  have hb : b < Nat.pow 2 64 := Nat.lt_of_le_of_lt hle ha
  have h128A : a < Nat.pow 2 128 := Nat.lt_trans ha (by decide)
  have h128B : b < Nat.pow 2 128 := Nat.lt_trans hb (by decide)
  have hA : (BitVec.ofNat 128 a).toNat < intWidthModulus .isize := by
    rw [bv_toNat_ofNat_of_lt h128A]; exact ha
  have hB : (BitVec.ofNat 128 b).toNat < intWidthModulus .isize := by
    rw [bv_toNat_ofNat_of_lt h128B]; exact hb
  rw [evalBinOp_sub_unsigned_eq .isize hA hB,
      bv_toNat_ofNat_of_lt h128A, bv_toNat_ofNat_of_lt h128B]
  have hM : intWidthModulus .isize = Nat.pow 2 64 := rfl
  rw [hM]
  have hMod : Nat.mod (a + (Nat.pow 2 64 - b)) (Nat.pow 2 64) = a - b := by
    have hAdd : a + (Nat.pow 2 64 - b) = (a - b) + Nat.pow 2 64 := by omega
    rw [hAdd]
    change ((a - b) + Nat.pow 2 64) % Nat.pow 2 64 = a - b
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hMod]

theorem eval_usize_mul {args : List Val} {base : MemoryState}
    {s1 s2 : SymValV2} {a b : Nat}
    (h1 : s1.evalFrom args base = some (usizeVal a))
    (h2 : s2.evalFrom args base = some (usizeVal b))
    (ha : a < Nat.pow 2 64) (hb : b < Nat.pow 2 64)
    (hProd : a * b < Nat.pow 2 64) :
    (SymValV2.binOp .mul s1 s2).evalFrom args base = some (usizeVal (a * b)) := by
  rw [SymValV2.evalFrom_binOp, h1, h2]
  dsimp only [valBinOp?, usizeVal]
  have h128A : a < Nat.pow 2 128 := Nat.lt_trans ha (by decide)
  have h128B : b < Nat.pow 2 128 := Nat.lt_trans hb (by decide)
  have hA : (BitVec.ofNat 128 a).toNat < intWidthModulus .isize := by
    rw [bv_toNat_ofNat_of_lt h128A]; exact ha
  have hB : (BitVec.ofNat 128 b).toNat < intWidthModulus .isize := by
    rw [bv_toNat_ofNat_of_lt h128B]; exact hb
  rw [evalBinOp_mul_unsigned_eq .isize hA hB,
      bv_toNat_ofNat_of_lt h128A, bv_toNat_ofNat_of_lt h128B]
  have hM : intWidthModulus .isize = Nat.pow 2 64 := rfl
  rw [hM]
  have hMod : Nat.mod (a * b) (Nat.pow 2 64) = a * b := Nat.mod_eq_of_lt hProd
  rw [hMod]

theorem eval_usize_div {args : List Val} {base : MemoryState}
    {s1 s2 : SymValV2} {a b : Nat}
    (h1 : s1.evalFrom args base = some (usizeVal a))
    (h2 : s2.evalFrom args base = some (usizeVal b))
    (ha : a < Nat.pow 2 64) (hbPos : 0 < b) (hb : b < Nat.pow 2 64) :
    (SymValV2.binOp .div s1 s2).evalFrom args base = some (usizeVal (a / b)) := by
  rw [SymValV2.evalFrom_binOp, h1, h2]
  dsimp only [valBinOp?, usizeVal]
  unfold evalBinOp; dsimp only
  rw [ite_bool_false (b := BinOp.div.isShift) rfl,
      ite_bool_false (b := !(IntWidth.beq .isize .isize && (false == false))) rfl]
  unfold evalArithOp; dsimp only
  rw [decodeScalar_usizeVal ha, decodeScalar_usizeVal hb]
  have hRNe : (Int.ofNat b == 0) = false := by
    change (Int.ofNat b == Int.ofNat 0) = false
    rw [int_ofNat_beq]; cases h : (b == 0) with
    | false => rfl
    | true => have := Nat.eq_of_beq_eq_true h; omega
  rw [ite_bool_false (b := true && (Int.ofNat b == 0)) (by rw [hRNe]; rfl),
      ite_bool_false (b := false && true && _) rfl]
  dsimp only [intTdiv, truncateScalar]
  rw [ite_bool_false (b := false) rfl]
  dsimp only
  rw [ite_bool_false (b := _ && BinOp.div.isUnchecked) (Bool.and_false _),
      ite_bool_false (b := BinOp.div.isOverflowing) rfl]
  have hDivLt : a / b < Nat.pow 2 64 := Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha
  have hDivLt128 : a / b < Nat.pow 2 128 := Nat.lt_trans hDivLt (by decide)
  have hBv : bvOfInt 128 (Int.ofNat (Nat.div a b)) = BitVec.ofNat 128 (a / b) := by
    unfold bvOfInt intEmod
    change BitVec.ofNat 128 ((a / b) % Nat.pow 2 128) = BitVec.ofNat 128 (a / b)
    rw [Nat.mod_eq_of_lt hDivLt128]
  rw [hBv, truncateBits_of_toNat_lt (by rw [bv_toNat_ofNat_of_lt hDivLt128]; exact hDivLt)]

theorem eval_usize_rem {args : List Val} {base : MemoryState}
    {s1 s2 : SymValV2} {a b : Nat}
    (h1 : s1.evalFrom args base = some (usizeVal a))
    (h2 : s2.evalFrom args base = some (usizeVal b))
    (ha : a < Nat.pow 2 64) (hbPos : 0 < b) (hb : b < Nat.pow 2 64) :
    (SymValV2.binOp .rem s1 s2).evalFrom args base = some (usizeVal (a % b)) := by
  rw [SymValV2.evalFrom_binOp, h1, h2]
  dsimp only [valBinOp?, usizeVal]
  unfold evalBinOp; dsimp only
  rw [ite_bool_false (b := BinOp.rem.isShift) rfl,
      ite_bool_false (b := !(IntWidth.beq .isize .isize && (false == false))) rfl]
  unfold evalArithOp; dsimp only
  rw [decodeScalar_usizeVal ha, decodeScalar_usizeVal hb]
  have hRNe : (Int.ofNat b == 0) = false := by
    change (Int.ofNat b == Int.ofNat 0) = false
    rw [int_ofNat_beq]; cases h : (b == 0) with
    | false => rfl
    | true => have := Nat.eq_of_beq_eq_true h; omega
  rw [ite_bool_false (b := true && (Int.ofNat b == 0)) (by rw [hRNe]; rfl),
      ite_bool_false (b := false && true && _) rfl]
  dsimp only [intTmod, truncateScalar]
  rw [ite_bool_false (b := false) rfl]
  dsimp only
  rw [ite_bool_false (b := _ && BinOp.rem.isUnchecked) (Bool.and_false _),
      ite_bool_false (b := BinOp.rem.isOverflowing) rfl]
  have hRemLt : a % b < Nat.pow 2 64 := Nat.lt_trans (Nat.mod_lt a hbPos) hb
  have hRemLt128 : a % b < Nat.pow 2 128 := Nat.lt_trans hRemLt (by decide)
  have hBv : bvOfInt 128 (Int.ofNat (Nat.mod a b)) = BitVec.ofNat 128 (a % b) := by
    unfold bvOfInt intEmod
    change BitVec.ofNat 128 ((a % b) % Nat.pow 2 128) = BitVec.ofNat 128 (a % b)
    rw [Nat.mod_eq_of_lt hRemLt128]
  rw [hBv, truncateBits_of_toNat_lt (by rw [bv_toNat_ofNat_of_lt hRemLt128]; exact hRemLt)]

theorem eval_u64_shr_usize {args : List Val} {base : MemoryState}
    {s1 s2 : SymValV2} {w : UInt64} {sh : Nat}
    (h1 : s1.evalFrom args base = some (u64Val w))
    (h2 : s2.evalFrom args base = some (usizeVal sh))
    (hSh : sh < 64) :
    (SymValV2.binOp .shr s1 s2).evalFrom args base =
      some (u64Val (w >>> UInt64.ofNat sh)) := by
  rw [SymValV2.evalFrom_binOp, h1, h2]
  dsimp only [valBinOp?, u64Val, usizeVal]
  have hW128 : w.toNat < Nat.pow 2 128 := Nat.lt_trans (u64_toNat_lt w) (by decide)
  have hW : (BitVec.ofNat 128 w.toNat).toNat < intWidthModulus .i64 := by
    rw [bv_toNat_ofNat_of_lt hW128]; exact u64_toNat_lt w
  have hSh128 : sh < Nat.pow 2 128 := Nat.lt_trans hSh (by decide)
  have hS : (BitVec.ofNat 128 sh).toNat < intWidthModulus .isize := by
    rw [bv_toNat_ofNat_of_lt hSh128]; exact Nat.lt_trans hSh (by decide)
  rw [evalBinOp_shr_unsigned_eq .i64 .isize hW hS]
  dsimp only
  rw [bv_toNat_ofNat_of_lt hW128, bv_toNat_ofNat_of_lt hSh128]
  have hModSh : Nat.mod sh IntWidth.i64.bitWidth = sh := Nat.mod_eq_of_lt hSh
  rw [hModSh]
  have hShrEq : (w >>> UInt64.ofNat sh).toNat = Nat.shiftRight w.toNat sh := by
    change (w.toBitVec >>> (UInt64.ofNat sh % 64).toNat).toNat = _
    have hShMod : (UInt64.ofNat sh % 64).toNat = sh := by
      change (sh % Nat.pow 2 64) % 64 = sh
      rw [Nat.mod_eq_of_lt (Nat.lt_trans hSh (by decide)), Nat.mod_eq_of_lt hSh]
    rw [hShMod, BitVec.toNat_ushiftRight]
    rfl
  rw [← hShrEq]

theorem eval_cast_u64_to_u8 {args : List Val} {base : MemoryState}
    {sv : SymValV2} {w : UInt64}
    (hEv : sv.evalFrom args base = some (u64Val w)) :
    (SymValV2.intCast tyU8 sv).evalFrom args base = some (byteVal (UInt8.ofNat w.toNat)) := by
  rw [SymValV2.evalFrom_intCast, hEv]
  dsimp only [valIntCast?, u64Val, byteVal]
  rw [evalIntToIntCast_unsigned .i64 .i8 false _]
  dsimp only
  have hW128 : w.toNat < Nat.pow 2 128 := Nat.lt_trans (u64_toNat_lt w) (by decide)
  rw [bv_toNat_ofNat_of_lt hW128]
  have h1 : intWidthModulus .i64 = Nat.pow 2 64 := rfl
  have h2 : intWidthModulus .i8 = 256 := rfl
  have hMod1 : Nat.mod w.toNat (Nat.pow 2 64) = w.toNat := Nat.mod_eq_of_lt (u64_toNat_lt w)
  rw [h1, h2, hMod1]
  rfl

private theorem uint8_ofNat_toNat_eq (b : UInt8) : UInt8.ofNat b.toNat = b := by
  apply uint8_eq_of_toNat_eq
  rw [uint8_ofNat_toNat, Nat.mod_eq_of_lt (u8_toNat_lt b)]

private theorem uint64_ofNat_toNat_eq (w : UInt64) : UInt64.ofNat w.toNat = w := by
  apply uint64_eq_of_toNat_eq
  exact toNat_uint64_ofNat_lt (u64_toNat_lt w)

private theorem nat_lor_mul_pow2 (a b k : Nat) (ha : a < Nat.pow 2 k) :
    Nat.lor a (b * Nat.pow 2 k) = a + b * Nat.pow 2 k := by
  have hLand : Nat.land a (b * Nat.pow 2 k) = 0 := by
    apply Anneal.NatBitwise.eq_of_testBit_eq
    intro i
    rw [Anneal.NatBitwise.testBit_land, Anneal.NatBitwise.zero_testBit]
    have hSl : b * Nat.pow 2 k = Nat.shiftLeft b k := (Nat.shiftLeft_eq b k).symm
    rw [hSl, Anneal.NatBitwise.testBit_shiftLeft]
    cases Nat.lt_or_ge i k with
    | inl hlt =>
      rw [decide_eq_false (Nat.not_le_of_gt hlt), Bool.false_and, Bool.and_false]
    | inr hge =>
      have haI : a < Nat.pow 2 i := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hge)
      rw [Anneal.NatBitwise.testBit_eq_false_of_lt haI, Bool.false_and]
  have hSum := Anneal.NatBitwise.lor_add_land a (b * Nat.pow 2 k)
  rw [hLand, Nat.add_zero] at hSum
  exact hSum

theorem u64_decodeUInt_le_8_eq_specLittleEndianLane (bs : List UInt8) (i : Nat) :
    UInt64.ofNat (decodeUInt .little
      [listGetD bs (8 * i) 0, listGetD bs (8 * i + 1) 0,
       listGetD bs (8 * i + 2) 0, listGetD bs (8 * i + 3) 0,
       listGetD bs (8 * i + 4) 0, listGetD bs (8 * i + 5) 0,
       listGetD bs (8 * i + 6) 0, listGetD bs (8 * i + 7) 0]) =
    specLittleEndianLane bs i := by
  let b : Nat → UInt8 := fun k => listGetD bs (8 * i + k) 0
  have hStep : ∀ (acc : UInt64) (k : Nat), k < 8 → acc.toNat < Nat.pow 2 (8 * k) →
      (acc ||| ((b k).toUInt64 <<< UInt64.ofNat (8 * k))).toNat =
        acc.toNat + (b k).toNat * Nat.pow 2 (8 * k) ∧
      (acc ||| ((b k).toUInt64 <<< UInt64.ofNat (8 * k))).toNat < Nat.pow 2 (8 * (k + 1)) := by
    intro acc k hk hAccLt
    have hShLt : 8 * k < 64 := by omega
    have hBLt : (b k).toNat < 256 := u8_toNat_lt (b k)
    have hBPow : (b k).toNat * Nat.pow 2 (8 * k) < Nat.pow 2 64 := by
      have hMul : (b k).toNat * Nat.pow 2 (8 * k) < Nat.pow 2 8 * Nat.pow 2 (8 * k) :=
        Nat.mul_lt_mul_of_pos_right hBLt (Nat.pow_pos (by decide))
      have hPowAdd : Nat.pow 2 8 * Nat.pow 2 (8 * k) = Nat.pow 2 (8 + 8 * k) := (nat_pow_add 2 8 (8 * k)).symm
      have hLe64 : Nat.pow 2 (8 + 8 * k) ≤ Nat.pow 2 64 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hShEq : ((b k).toUInt64 <<< UInt64.ofNat (8 * k)).toNat = (b k).toNat * Nat.pow 2 (8 * k) := by
      change ((b k).toUInt64.toBitVec <<< (UInt64.ofNat (8 * k) % 64).toNat).toNat = _
      have hMod64 : (UInt64.ofNat (8 * k) % 64).toNat = 8 * k := by
        change (8 * k % Nat.pow 2 64) % 64 = 8 * k
        rw [Nat.mod_eq_of_lt (Nat.lt_trans hShLt (by decide)), Nat.mod_eq_of_lt hShLt]
      rw [hMod64, BitVec.toNat_shiftLeft]
      have hBTo64 : (b k).toUInt64.toBitVec.toNat = (b k).toNat := uint8_toUInt64_toNat (b k)
      rw [hBTo64, Nat.shiftLeft_eq]
      change ((b k).toNat * Nat.pow 2 (8 * k)) % Nat.pow 2 64 = _
      exact Nat.mod_eq_of_lt hBPow
    have hOrEq : (acc ||| ((b k).toUInt64 <<< UInt64.ofNat (8 * k))).toNat =
        Nat.lor acc.toNat ((b k).toNat * Nat.pow 2 (8 * k)) := by
      rw [← hShEq]; exact BitVec.toNat_or acc.toBitVec _
    rw [hOrEq, nat_lor_mul_pow2 acc.toNat (b k).toNat (8 * k) hAccLt]
    refine ⟨rfl, ?_⟩
    have hPowStep : Nat.pow 2 (8 * (k + 1)) = 256 * Nat.pow 2 (8 * k) := by
      have hE : 8 * (k + 1) = 8 + 8 * k := by omega
      rw [hE, nat_pow_add 2 8 (8 * k)]
    have h1 : (b k).toNat + 1 ≤ 256 := by omega
    have h2 : ((b k).toNat + 1) * Nat.pow 2 (8 * k) ≤ 256 * Nat.pow 2 (8 * k) :=
      Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega
  apply uint64_eq_of_toNat_eq
  have hDec : decodeUInt .little [b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7] =
      (b 0).toNat + (b 1).toNat * Nat.pow 2 8 + (b 2).toNat * Nat.pow 2 16 +
      (b 3).toNat * Nat.pow 2 24 + (b 4).toNat * Nat.pow 2 32 +
      (b 5).toNat * Nat.pow 2 40 + (b 6).toNat * Nat.pow 2 48 +
      (b 7).toNat * Nat.pow 2 56 := by
    dsimp only [decodeUInt, natOfLeBytes]
    have h8 : Nat.pow 2 8 = 256 := rfl
    have h16 : Nat.pow 2 16 = 65536 := rfl
    have h24 : Nat.pow 2 24 = 16777216 := rfl
    have h32 : Nat.pow 2 32 = 4294967296 := rfl
    have h40 : Nat.pow 2 40 = 1099511627776 := rfl
    have h48 : Nat.pow 2 48 = 281474976710656 := rfl
    have h56 : Nat.pow 2 56 = 72057594037927936 := rfl
    rw [h8, h16, h24, h32, h40, h48, h56]
    omega
  have hR8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  unfold specLittleEndianLane
  rw [hR8]
  dsimp only [List.foldl]
  have h0 := hStep 0 0 (by decide) (by decide)
  have h1 := hStep _ 1 (by decide) h0.2
  have h2 := hStep _ 2 (by decide) h1.2
  have h3 := hStep _ 3 (by decide) h2.2
  have h4 := hStep _ 4 (by decide) h3.2
  have h5 := hStep _ 5 (by decide) h4.2
  have h6 := hStep _ 6 (by decide) h5.2
  have h7 := hStep _ 7 (by decide) h6.2
  have hB0 : listGetD bs (8 * i) 0 = b 0 := by dsimp only [b]; rw [Nat.add_zero]
  rw [hB0]
  have hLt64 : decodeUInt .little [b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7] < Nat.pow 2 64 := by
    have h := natOfLeBytes_lt_pow2 [b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7]
    have hL : 8 * [b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7].length = 64 := rfl
    rw [hL] at h; exact h
  change decodeUInt .little [b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7] % Nat.pow 2 64 = _
  rw [Nat.mod_eq_of_lt hLt64, hDec]
  dsimp only [b] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  rw [h7.1, h6.1, h5.1, h4.1, h3.1, h2.1, h1.1, h0.1]
  have hZ : (0 : UInt64).toNat = 0 := rfl
  have hP0 : Nat.pow 2 (8 * 0) = 1 := rfl
  rw [hZ, hP0, Nat.zero_add, Nat.mul_one]

theorem eval_intFromLeBytes_u64 {args : List Val} {base : MemoryState}
    {sv : SymValV2} {b0 b1 b2 b3 b4 b5 b6 b7 : UInt8}
    (hEv : sv.evalFrom args base =
      some (.array [byteVal b0, byteVal b1, byteVal b2, byteVal b3,
                    byteVal b4, byteVal b5, byteVal b6, byteVal b7])) :
    (SymValV2.intFromBytes .little .i64 false sv).evalFrom args base =
      some (u64Val (UInt64.ofNat (decodeUInt .little [b0, b1, b2, b3, b4, b5, b6, b7]))) := by
  rw [SymValV2.evalFrom_intFromBytes, hEv]
  dsimp only
  unfold valIntFromBytes?; dsimp only
  rw [ite_bool_true (b := Nat.beq ([byteVal b0, byteVal b1, byteVal b2, byteVal b3,
      byteVal b4, byteVal b5, byteVal b6, byteVal b7] : List Val).length IntWidth.i64.byteSize) rfl]
  dsimp only [byteArrayVals?, byteVal, u64Val]
  have hWf : ∀ x : UInt8,
      (IntWidth.beq .i8 .i8 && !false && ScalarVal.wf ⟨.i8, false, BitVec.ofNat 128 x.toNat⟩) = true := fun x => by
    have hT := truncateBits_of_toNat_lt (w := .i8) (x := BitVec.ofNat 128 x.toNat)
      (by rw [bv_toNat_ofNat_of_lt (Nat.lt_trans (u8_toNat_lt x) (by decide))]; exact u8_toNat_lt x)
    change (true && true && (truncateBits .i8 (BitVec.ofNat 128 x.toNat) == BitVec.ofNat 128 x.toNat)) = true
    rw [hT, beq_self_eq_true]; rfl
  rw [ite_bool_true (hWf b0), ite_bool_true (hWf b1), ite_bool_true (hWf b2), ite_bool_true (hWf b3),
      ite_bool_true (hWf b4), ite_bool_true (hWf b5), ite_bool_true (hWf b6), ite_bool_true (hWf b7)]
  dsimp only
  have hB : ∀ x : UInt8, (BitVec.ofNat 128 x.toNat).toNat = x.toNat :=
    fun x => bv_toNat_ofNat_of_lt (Nat.lt_trans (u8_toNat_lt x) (by decide))
  have hU : ∀ x : UInt8, UInt8.ofNat (BitVec.ofNat 128 x.toNat).toNat = x := fun x => by
    rw [hB x]; exact uint8_ofNat_toNat_eq x
  rw [hU b0, hU b1, hU b2, hU b3, hU b4, hU b5, hU b6, hU b7]
  have hLt64 : decodeUInt .little [b0, b1, b2, b3, b4, b5, b6, b7] < Nat.pow 2 64 := by
    have h := natOfLeBytes_lt_pow2 [b0, b1, b2, b3, b4, b5, b6, b7]
    have hL : 8 * [b0, b1, b2, b3, b4, b5, b6, b7].length = 64 := rfl
    rw [hL] at h; exact h
  have hLt128 : decodeUInt .little [b0, b1, b2, b3, b4, b5, b6, b7] < Nat.pow 2 128 :=
    Nat.lt_trans hLt64 (by decide)
  have hU64Nat : (UInt64.ofNat (decodeUInt .little [b0, b1, b2, b3, b4, b5, b6, b7])).toNat =
      decodeUInt .little [b0, b1, b2, b3, b4, b5, b6, b7] :=
    toNat_uint64_ofNat_lt hLt64
  rw [hU64Nat, truncateBits_of_toNat_lt (by rw [bv_toNat_ofNat_of_lt hLt128]; exact hLt64)]

/-! ### In-Memory Byte Slice & U64 Slice Invariants (`ByteSliceInv` & `U64SliceInv`) -/

def ByteSliceInv (m : MemoryState) (isMut : Bool) (p : PtrVal) (len : UInt64) (bs : List UInt8) : Prop :=
  bs.length = len.toNat ∧
  len.toNat < isizeMaxBytes ∧
  (p.allocId = none → p.offsetBytes.toNat ≠ 0 ∧ len.toNat = 0 ∧ bs = []) ∧
  (∀ aid, p.allocId = some aid →
    ∃ a, findAllocation aid m.allocations = some a ∧
      a.live = true ∧
      p.offsetBytes.toNat + len.toNat ≤ a.bytes.length ∧
      a.bytes.length < Nat.pow 2 64 ∧
      (isMut = true → 0 < len.toNat → a.mutability = .mut) ∧
      isSliceAllInit ((a.bytes.drop p.offsetBytes.toNat).take len.toNat) = true ∧
      (∀ i, i < len.toNat →
        loadIndirectV2 m tyU8 ⟨aid, p.offsetBytes.toNat + i⟩ = .ok (some (byteVal (listGetD bs i 0)))))

def U64SliceInv (m : MemoryState) (isMut : Bool) (p : PtrVal) (len : UInt64) (ws : List UInt64) : Prop :=
  ws.length = len.toNat ∧
  len.toNat * 8 < isizeMaxBytes ∧
  (p.allocId = none → p.offsetBytes.toNat ≠ 0 ∧ len.toNat = 0 ∧ p.offsetBytes.toNat % 8 = 0 ∧ ws = []) ∧
  (∀ aid, p.allocId = some aid →
    ∃ a, findAllocation aid m.allocations = some a ∧
      a.live = true ∧
      p.offsetBytes.toNat + len.toNat * 8 ≤ a.bytes.length ∧
      a.bytes.length < Nat.pow 2 64 ∧
      isAligned a p.offsetBytes.toNat 3 = true ∧
      (isMut = true → 0 < len.toNat → a.mutability = .mut) ∧
      isSliceAllInit ((a.bytes.drop p.offsetBytes.toNat).take (len.toNat * 8)) = true ∧
      (∀ i, i < len.toNat →
        loadIndirectV2 m tyU64 ⟨aid, p.offsetBytes.toNat + 8 * i⟩ = .ok (some (u64Val (listGetD ws i 0)))))

private theorem loadIndirectV2_u8_of_alloc {m : MemoryState} {aid off : Nat} {a : Allocation} {b : UInt8}
    (hFind : findAllocation aid m.allocations = some a)
    (hLive : a.live = true)
    (hBnd : off + 1 ≤ a.bytes.length)
    (hInit : initBytes? ((a.bytes.drop off).take 1) = some [b]) :
    loadIndirectV2 m tyU8 ⟨aid, off⟩ = .ok (some (byteVal b)) := by
  unfold loadIndirectV2
  rw [show layoutOfTyV2 tyU8 = some ⟨1, 0⟩ from rfl]
  dsimp only
  have hRd := readBytes_ok_of_alloc (m := m) (place := ⟨aid, off⟩) (size := 1) (alignLog2 := 0)
    hFind hLive (Nat.ble_eq_true_of_le hBnd) (isAligned_zero a off)
  rw [hRd]; dsimp only
  unfold decodeValV2 decodeVal
  rw [show layoutOfTy tyU8 = some ⟨1, 0⟩ from rfl]
  dsimp only
  have hLen1 : ((a.bytes.drop off).take 1).length = 1 := list_drop_take_len off 1 a.bytes hBnd
  rw [ite_bool_false (b := !Nat.beq ((a.bytes.drop off).take 1).length 1) (by rw [hLen1]; rfl),
      ite_bool_false (b := Nat.beq 1 0) rfl, hInit]
  dsimp only
  have hDec1 : decodeUInt profileV2TargetEndian [b] = b.toNat := by
    dsimp only [profileV2TargetEndian, decodeUInt, natOfLeBytes]; omega
  rw [hDec1]
  dsimp only [evalConstLit, byteVal]
  rw [truncateBits_of_toNat_lt (by rw [bv_toNat_ofNat_of_lt (Nat.lt_trans (u8_toNat_lt b) (by decide))]; exact u8_toNat_lt b),
      ite_bool_false (b := BitVec.ofNat 128 b.toNat != BitVec.ofNat 128 b.toNat) (by unfold bne; rw [beq_self_eq_true]; rfl)]

private theorem loadIndirectV2_u64_of_alloc {m : MemoryState} {aid off : Nat} {a : Allocation} {us : List UInt8}
    (hFind : findAllocation aid m.allocations = some a)
    (hLive : a.live = true)
    (hBnd : off + 8 ≤ a.bytes.length)
    (hAl : isAligned a off 3 = true)
    (hInit : initBytes? ((a.bytes.drop off).take 8) = some us) :
    loadIndirectV2 m tyU64 ⟨aid, off⟩ = .ok (some (u64Val (UInt64.ofNat (decodeUInt .little us)))) := by
  unfold loadIndirectV2
  rw [show layoutOfTyV2 tyU64 = some ⟨8, 3⟩ from rfl]
  dsimp only
  have hRd := readBytes_ok_of_alloc (m := m) (place := ⟨aid, off⟩) (size := 8) (alignLog2 := 3)
    hFind hLive (Nat.ble_eq_true_of_le hBnd) hAl
  rw [hRd]; dsimp only
  unfold decodeValV2 decodeVal
  rw [show layoutOfTy tyU64 = some ⟨8, 3⟩ from rfl]
  dsimp only
  have hLen8 : ((a.bytes.drop off).take 8).length = 8 := list_drop_take_len off 8 a.bytes hBnd
  rw [ite_bool_false (b := !Nat.beq ((a.bytes.drop off).take 8).length 8) (by rw [hLen8]; rfl),
      ite_bool_false (b := Nat.beq 8 0) rfl, hInit]
  dsimp only [evalConstLit, profileV2TargetEndian, u64Val]
  have hUsLen : us.length = 8 := by
    have hL : ∀ (xs : List AllocByte) (ys : List UInt8), initBytes? xs = some ys → ys.length = xs.length := by
      intro xs
      induction xs with
      | nil => intro ys h; cases h; rfl
      | cons x xr ih =>
        intro ys h
        cases x with
        | uninit => cases h
        | init b _ =>
          unfold initBytes? at h
          cases hr : initBytes? xr with
          | none => rw [hr] at h; cases h
          | some yr => rw [hr] at h; cases h; exact congrArg Nat.succ (ih yr hr)
    rw [hL _ _ hInit, hLen8]
  have hLt64 : decodeUInt .little us < Nat.pow 2 64 := by
    have h := natOfLeBytes_lt_pow2 us; rw [hUsLen] at h; exact h
  have hLt128 : decodeUInt .little us < Nat.pow 2 128 := Nat.lt_trans hLt64 (by decide)
  rw [toNat_uint64_ofNat_lt hLt64,
      truncateBits_of_toNat_lt (by rw [bv_toNat_ofNat_of_lt hLt128]; exact hLt64),
      ite_bool_false (b := BitVec.ofNat 128 (decodeUInt .little us) != BitVec.ofNat 128 (decodeUInt .little us))
        (by unfold bne; rw [beq_self_eq_true]; rfl)]

private theorem initBytes?_take_1_getD :
    ∀ (bs : List AllocByte) (us : List UInt8) (i : Nat),
      initBytes? bs = some us → i < bs.length →
      initBytes? ((bs.drop i).take 1) = some [listGetD us i 0]
  | [], _, _, _, hi => by cases hi
  | .uninit :: _, _, _, h, _ => by cases h
  | .init b _ :: rest, us, i, h, hi => by
    unfold initBytes? at h
    cases hr : initBytes? rest with
    | none => rw [hr] at h; cases h
    | some ur =>
      rw [hr] at h; cases h
      cases i with
      | zero => rfl
      | succ j => exact initBytes?_take_1_getD rest ur j hr (Nat.lt_of_succ_lt_succ hi)

private theorem initBytes?_drop_take_sub (bs : List AllocByte) (us : List UInt8) (off n : Nat)
    (hInit : initBytes? bs = some us) :
    initBytes? ((bs.drop off).take n) = some ((us.drop off).take n) := by
  have hDrop : ∀ (xs : List AllocByte) (ys : List UInt8) (k : Nat),
      initBytes? xs = some ys → initBytes? (xs.drop k) = some (ys.drop k) := by
    intro xs
    induction xs with
    | nil => intro ys k h; cases h; cases k <;> rfl
    | cons x xr ih =>
      intro ys k h
      cases x with
      | uninit => cases h
      | init b _ =>
        unfold initBytes? at h
        cases hr : initBytes? xr with
        | none => rw [hr] at h; cases h
        | some yr =>
          rw [hr] at h; cases h
          cases k with
          | zero => dsimp only [List.drop]; unfold initBytes?; rw [hr]
          | succ m => exact ih yr m hr
  have hTake : ∀ (xs : List AllocByte) (ys : List UInt8) (k : Nat),
      initBytes? xs = some ys → initBytes? (xs.take k) = some (ys.take k) := by
    intro xs
    induction xs with
    | nil => intro ys k h; cases h; cases k <;> rfl
    | cons x xr ih =>
      intro ys k h
      cases x with
      | uninit => cases h
      | init b _ =>
        unfold initBytes? at h
        cases hr : initBytes? xr with
        | none => rw [hr] at h; cases h
        | some yr =>
          rw [hr] at h; cases h
          cases k with
          | zero => rfl
          | succ m => dsimp only [List.take]; unfold initBytes?; rw [ih yr m hr]
  exact hTake _ _ n (hDrop _ _ off hInit)

theorem byteSliceInv_of_refValid {cm : CallerMemory} {reqMut : Mutability}
    {p : PtrVal} {len : UInt64}
    (hCM : validCallerMemory cm = true)
    (hRef : refsValidInMem (entryMemoryWithCaller cm) (.ref reqMut (.slice tyU8)) (.slicePtr p len) = true) :
    ∃ bs : List UInt8, ByteSliceInv (entryMemoryWithCaller cm) (Mutability.beq reqMut .mut) p len bs := by
  have hSc := sliceCheck_of_refValidInMem (refValidInMem_of_refsValidInMem hRef)
  let ⟨_, hLenLt, hNone, hSome⟩ := sliceFromRawPartsCheck_u8_inv hSc
  cases hAid : p.allocId with
  | none =>
    let ⟨hNz, hL0⟩ := hNone hAid
    refine ⟨[], hL0.symm, hLenLt, (fun _ => ⟨hNz, hL0, rfl⟩), (fun aid h => by rw [hAid] at h; cases h)⟩
  | some aid =>
    let ⟨a, hFind, hLive, hBnd, hMut, hInit⟩ := hSome aid hAid
    have hAllocLt : a.bytes.length < Nat.pow 2 64 := entryMemoryWithCaller_bytes_lt cm hCM hFind
    let ⟨bs, hBsLen, hInitBs⟩ := initBytes?_of_isSliceAllInit _ hInit
    have hSliceLen : ((a.bytes.drop p.offsetBytes.toNat).take len.toNat).length = len.toNat :=
      list_drop_take_len p.offsetBytes.toNat len.toNat a.bytes hBnd
    rw [hSliceLen] at hBsLen
    refine ⟨bs, hBsLen, hLenLt, (fun h => by rw [hAid] at h; cases h), ?_⟩
    intro aid' hAid'; rw [hAid] at hAid'; cases hAid'
    refine ⟨a, hFind, hLive, hBnd, hAllocLt, hMut, hInit, ?_⟩
    intro i hi
    have hSub : ((a.bytes.drop (p.offsetBytes.toNat + i)).take 1) =
        (((a.bytes.drop p.offsetBytes.toNat).take len.toNat).drop i).take 1 := by
      rw [list_take_drop, list_drop_drop, list_take_take_le _ (by omega)]
    have hInit1 : initBytes? ((a.bytes.drop (p.offsetBytes.toNat + i)).take 1) = some [listGetD bs i 0] := by
      rw [hSub]
      exact initBytes?_take_1_getD _ bs i hInitBs (by rw [hSliceLen]; exact hi)
    exact loadIndirectV2_u8_of_alloc hFind hLive (by omega) hInit1

theorem u64SliceInv_of_refValid {cm : CallerMemory} {reqMut : Mutability}
    {p : PtrVal} {len : UInt64}
    (hCM : validCallerMemory cm = true)
    (hRef : refsValidInMem (entryMemoryWithCaller cm) (.ref reqMut (.slice tyU64)) (.slicePtr p len) = true) :
    ∃ ws : List UInt64, U64SliceInv (entryMemoryWithCaller cm) (Mutability.beq reqMut .mut) p len ws := by
  have hOk := refValidInMem_of_refsValidInMem hRef
  unfold refValidInMem at hOk
  dsimp only at hOk
  rw [ite_bool_false (rfl : (!isSizedNoRefV2Ty tyU64 && !isOwnedDataTyV2 tyU64) = false),
      show layoutOfTyV2 tyU64 = some ⟨8, 3⟩ from rfl] at hOk
  dsimp only at hOk
  cases hSc : sliceFromRawPartsCheck (entryMemoryWithCaller cm) (Mutability.beq reqMut .mut) 8 3 p len with
  | error k => rw [hSc] at hOk; cases hOk
  | ok _ =>
    unfold sliceFromRawPartsCheck at hSc
    cases hRaw : sliceRefRawCheck (entryMemoryWithCaller cm) (Mutability.beq reqMut .mut) 8 3 p len with
    | error k => rw [hRaw] at hSc; cases hSc
    | ok optAlloc =>
      rw [hRaw] at hSc
      unfold sliceRefRawCheck at hRaw
      have ⟨hNotTot, h1⟩ := ite_err_eq_ok hRaw
      have hTotLt : len.toNat * 8 < isizeMaxBytes := by
        cases hB : Nat.blt (len.toNat * 8) isizeMaxBytes with
        | true => exact lt_of_blt_true hB
        | false => rw [hB] at hNotTot; cases hNotTot
      cases hAid : p.allocId with
      | none =>
        rw [hAid] at h1; dsimp only at h1
        have ⟨hOr, h2⟩ := ite_err_eq_ok h1
        have ⟨hModErr, _⟩ := ite_err_eq_ok h2
        have hNz : p.offsetBytes.toNat ≠ 0 := fun h0 => by rw [h0] at hOr; cases hOr
        have hL0 : len.toNat = 0 := by
          cases hZ : len.toNat with
          | zero => rfl
          | succ k =>
            have hPos : Nat.blt 0 ((k + 1) * 8) = true := blt_true_of_lt (by omega)
            rw [hZ, hPos] at hOr
            cases hB0 : Nat.beq p.offsetBytes.toNat 0 with
            | true => rw [hB0] at hOr; cases hOr
            | false => rw [hB0] at hOr; cases hOr
        have hMod8 : p.offsetBytes.toNat % 8 = 0 := by
          cases hM : Nat.beq (Nat.mod p.offsetBytes.toNat (Nat.pow 2 3)) 0 with
          | true => exact Nat.eq_of_beq_eq_true hM
          | false => rw [hM] at hModErr; cases hModErr
        exact ⟨[], hL0.symm, hTotLt, (fun _ => ⟨hNz, hL0, hMod8, rfl⟩), (fun aid h => by rw [hAid] at h; cases h)⟩
      | some aid =>
        rw [hAid] at h1; dsimp only at h1
        cases hFind : findAllocation aid (entryMemoryWithCaller cm).allocations with
        | none => rw [hFind] at h1; cases h1
        | some a =>
          rw [hFind] at h1; dsimp only at h1
          have ⟨hG1, h3⟩ := ite_err_eq_ok h1
          have ⟨hG2, h4⟩ := ite_err_eq_ok h3
          cases h4
          have ⟨hG3, _⟩ := ite_err_eq_ok hSc
          have hLive : a.live = true := by
            cases hL : a.live with | true => rfl | false => rw [hL] at hG1; cases hG1
          have hInB : isInBounds a p.offsetBytes.toNat (len.toNat * 8) = true := by
            cases hB : isInBounds a p.offsetBytes.toNat (len.toNat * 8) with
            | true => rfl | false => rw [hLive, hB] at hG1; cases hG1
          have hAl : isAligned a p.offsetBytes.toNat 3 = true := by
            cases hA : isAligned a p.offsetBytes.toNat 3 with
            | true => rfl | false => rw [hLive, hInB, hA] at hG1; cases hG1
          have hMut : Mutability.beq reqMut .mut = true → 0 < len.toNat → a.mutability = .mut := by
            intro hm hPos
            have hPosB : Nat.blt 0 (len.toNat * 8) = true := blt_true_of_lt (by omega)
            rw [hm, hPosB] at hG2
            cases hM : Mutability.beq a.mutability .mut with
            | true => exact Mutability.beq_iff.mp hM
            | false => rw [hM] at hG2; cases hG2
          have hInit : isSliceAllInit ((a.bytes.drop p.offsetBytes.toNat).take (len.toNat * 8)) = true := by
            cases hI : isSliceAllInit ((a.bytes.drop p.offsetBytes.toNat).take (len.toNat * 8)) with
            | true => rfl | false => rw [hI] at hG3; cases hG3
          have hBnd : p.offsetBytes.toNat + len.toNat * 8 ≤ a.bytes.length := Nat.le_of_ble_eq_true hInB
          have hAllocLt : a.bytes.length < Nat.pow 2 64 := entryMemoryWithCaller_bytes_lt cm hCM hFind
          let ⟨us, _, hInitUs⟩ := initBytes?_of_isSliceAllInit _ hInit
          let ws : List UInt64 := (List.range len.toNat).map fun i =>
            UInt64.ofNat (decodeUInt .little ((us.drop (8 * i)).take 8))
          have hWsLen : ws.length = len.toNat := by
            have hMapLen : ∀ {α β : Type} (f : α → β) (xs : List α), (xs.map f).length = xs.length := by
              intro _ _ f xs; induction xs with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ ih
            have hRangeLen : ∀ n : Nat, (List.range n).length = n := by
              intro n; induction n with
              | zero => rfl
              | succ k ih =>
                rw [list_range_succ]
                have hAppLen : ∀ {α : Type} (x y : List α), (x ++ y).length = x.length + y.length := by
                  intro _ x y; induction x with
                  | nil => exact (Nat.zero_add _).symm
                  | cons _ _ ih2 => change (_ ++ y).length + 1 = (_ + 1) + y.length; omega
                rw [hAppLen, ih]; rfl
            exact (hMapLen _ _).trans (hRangeLen len.toNat)
          have hWsGet : ∀ i, i < len.toNat →
              listGetD ws i 0 = UInt64.ofNat (decodeUInt .little ((us.drop (8 * i)).take 8)) := by
            intro i hi
            have hMapGet : ∀ {α β : Type} (f : α → β) (d1 : α) (d2 : β) (xs : List α) (k : Nat),
                k < xs.length → listGetD (xs.map f) k d2 = f (listGetD xs k d1) := by
              intro _ _ f d1 d2 xs
              induction xs with
              | nil => intro _ hk; cases hk
              | cons _ _ ih =>
                intro k hk
                cases k with | zero => rfl | succ j => exact ih j (Nat.lt_of_succ_lt_succ hk)
            have hRangeGet : ∀ (n k : Nat), k < n → listGetD (List.range n) k 0 = k := by
              intro n
              induction n with
              | zero => intro _ hk; cases hk
              | succ m ih =>
                intro k hk
                rw [list_range_succ]
                have hAppGet : ∀ (x y : List Nat) (idx : Nat),
                    listGetD (x ++ y) idx 0 = if idx < x.length then listGetD x idx 0 else listGetD y (idx - x.length) 0 := by
                  intro x y
                  induction x with
                  | nil =>
                    intro idx
                    change listGetD y idx 0 = if idx < 0 then 0 else listGetD y (idx - 0) 0
                    rw [Nat.sub_zero, ite_prop_false (Nat.not_lt_zero idx)]
                  | cons _ rest ih2 =>
                    intro idx; cases idx with
                    | zero => rfl
                    | succ j =>
                      change listGetD (rest ++ y) j 0 = _; rw [ih2 j]
                      dsimp only [List.length]
                      cases hLt : decide (j < rest.length) with
                      | true =>
                        have hj := of_decide_eq_true hLt
                        rw [ite_prop_true hj, ite_prop_true (Nat.succ_lt_succ hj)]; rfl
                      | false =>
                        have hj := of_decide_eq_false hLt
                        rw [ite_prop_false hj, ite_prop_false (by omega : ¬ j + 1 < rest.length + 1),
                            Nat.succ_sub_succ]
                have hRLen : ∀ m : Nat, (List.range m).length = m := by
                  intro m; induction m with
                  | zero => rfl
                  | succ r ihr =>
                    rw [list_range_succ]
                    have hAL : ∀ (x y : List Nat), (x ++ y).length = x.length + y.length := by
                      intro x y; induction x with
                      | nil => exact (Nat.zero_add _).symm
                      | cons _ _ ih3 => change (_ ++ y).length + 1 = (_ + 1) + y.length; omega
                    rw [hAL, ihr]; rfl
                rw [hAppGet, hRLen]
                cases hLt : decide (k < m) with
                | true => have hkm := of_decide_eq_true hLt; rw [ite_prop_true hkm, ih k hkm]
                | false =>
                  have hkm := of_decide_eq_false hLt; rw [ite_prop_false hkm]
                  have hEq : k = m := by omega
                  subst hEq; rw [Nat.sub_self]; rfl
            have hRLen : (List.range len.toNat).length = len.toNat := by
              have hMapLen : ∀ {α β : Type} (f : α → β) (xs : List α), (xs.map f).length = xs.length := by
                intro _ _ f xs; induction xs with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ ih
              rw [← hMapLen (fun i => UInt64.ofNat (decodeUInt .little ((us.drop (8 * i)).take 8)))]; exact hWsLen
            rw [hMapGet _ 0 0 _ i (by rw [hRLen]; exact hi), hRangeGet len.toNat i hi]
          refine ⟨ws, hWsLen, hTotLt, (fun h => by rw [hAid] at h; cases h), ?_⟩
          intro aid' hAid'; rw [hAid] at hAid'; cases hAid'
          refine ⟨a, hFind, hLive, hBnd, hAllocLt, hAl, hMut, hInit, ?_⟩
          intro i hi
          have hAlI : isAligned a (p.offsetBytes.toNat + 8 * i) 3 = true := by
            unfold isAligned at hAl ⊢
            have hP := (Bool.and_eq_true _ _).mp hAl
            have hM0 : p.offsetBytes.toNat % 8 = 0 := Nat.eq_of_beq_eq_true hP.2
            have hMI : (p.offsetBytes.toNat + 8 * i) % 8 = 0 := by omega
            rw [hP.1]; change true && Nat.beq ((p.offsetBytes.toNat + 8 * i) % 8) 0 = true; rw [hMI]; rfl
          have hSub : (a.bytes.drop (p.offsetBytes.toNat + 8 * i)).take 8 =
              (((a.bytes.drop p.offsetBytes.toNat).take (len.toNat * 8)).drop (8 * i)).take 8 := by
            rw [list_take_drop, list_drop_drop, list_take_take_le _ (by omega)]
          have hInit8 : initBytes? ((a.bytes.drop (p.offsetBytes.toNat + 8 * i)).take 8) =
              some ((us.drop (8 * i)).take 8) := by
            rw [hSub]; exact initBytes?_drop_take_sub _ us (8 * i) 8 hInitUs
          rw [hWsGet i hi]
          exact loadIndirectV2_u64_of_alloc hFind hLive (by omega) hAlI hInit8

theorem readByteSlice_of_inv {cm : CallerMemory} {isMut : Bool} {p : PtrVal} {len : UInt64} {bs : List UInt8}
    (hInv : ByteSliceInv (entryMemoryWithCaller cm) isMut p len bs) :
    readByteSlice cm p len.toNat = some bs := by
  let ⟨hLen, _, hNone, hSome⟩ := hInv
  unfold readByteSlice
  cases hAid : p.allocId with
  | none =>
    let ⟨_, hL0, hNil⟩ := hNone hAid
    rw [hL0, hNil]; rfl
  | some aid =>
    let ⟨_, _, _, _, _, _, _, hLoad⟩ := hSome aid hAid
    apply listMapOpt_range_getD 0 _ len.toNat bs hLen
    intro i hi
    rw [hLoad i hi]
    dsimp only [extractU8?, byteVal]
    have hB := bv_toNat_ofNat_of_lt (Nat.lt_trans (u8_toNat_lt (listGetD bs i 0)) (by decide : 256 < Nat.pow 2 128))
    rw [hB, uint8_ofNat_toNat_eq]

theorem readU64Slice_of_inv {cm : CallerMemory} {isMut : Bool} {p : PtrVal} {len : UInt64} {ws : List UInt64}
    (hInv : U64SliceInv (entryMemoryWithCaller cm) isMut p len ws) :
    readU64Slice cm p len.toNat = some ws := by
  let ⟨hLen, _, hNone, hSome⟩ := hInv
  unfold readU64Slice
  cases hAid : p.allocId with
  | none =>
    let ⟨_, hL0, _, hNil⟩ := hNone hAid
    rw [hL0, hNil]; rfl
  | some aid =>
    let ⟨_, _, _, _, _, _, _, _, hLoad⟩ := hSome aid hAid
    apply listMapOpt_range_getD 0 _ len.toNat ws hLen
    intro i hi
    rw [hLoad i hi]
    dsimp only [extractU64?, u64Val]
    have hW := bv_toNat_ofNat_of_lt (Nat.lt_trans (u64_toNat_lt (listGetD ws i 0)) (by decide : Nat.pow 2 64 < Nat.pow 2 128))
    rw [hW, uint64_ofNat_toNat_eq]

theorem refValidInMem_shared_of_byteSliceInv {m : MemoryState} {isMut : Bool}
    {p : PtrVal} {len : UInt64} {bs : List UInt8}
    (hInv : ByteSliceInv m isMut p len bs) :
    refValidInMem m .shared (.slice tyU8) (.slicePtr p len) = .ok () := by
  let ⟨_, hLenLt, hNone, hSome⟩ := hInv
  apply refValidInMem_of_sliceCheck (v := .slicePtr p len)
  rw [show Mutability.beq .shared .mut = false from rfl]
  unfold sliceFromRawPartsCheck sliceRefRawCheck
  have hTot : Nat.blt (len.toNat * 1) isizeMaxBytes = true := by
    rw [Nat.mul_one]; exact blt_true_of_lt hLenLt
  rw [ite_bool_false (b := !Nat.blt (len.toNat * 1) isizeMaxBytes) (by rw [hTot]; rfl)]
  cases hAid : p.allocId with
  | none =>
    let ⟨hNz, hL0, _⟩ := hNone hAid
    dsimp only
    have hNzB : Nat.beq p.offsetBytes.toNat 0 = false := by
      cases h : Nat.beq p.offsetBytes.toNat 0 with
      | false => rfl | true => exact False.elim (hNz (Nat.eq_of_beq_eq_true h))
    have hPos0 : Nat.blt 0 (len.toNat * 1) = false := by rw [hL0]; rfl
    have hMod1 : Nat.beq (Nat.mod p.offsetBytes.toNat (Nat.pow 2 0)) 0 = true := by
      change Nat.beq (p.offsetBytes.toNat % 1) 0 = true; rw [Nat.mod_one]; rfl
    rw [ite_bool_false (by rw [hNzB, hPos0]; rfl),
        ite_bool_false (by rw [hMod1]; rfl)]
  | some aid =>
    let ⟨a, hFind, hLive, hBnd, _, _, hInit, _⟩ := hSome aid hAid
    dsimp only; rw [hFind]; dsimp only
    have hInB : isInBounds a p.offsetBytes.toNat (len.toNat * 1) = true := by
      unfold isInBounds; rw [Nat.mul_one]; exact Nat.ble_eq_true_of_le hBnd
    have hAl0 : isAligned a p.offsetBytes.toNat 0 = true := isAligned_zero a p.offsetBytes.toNat
    rw [ite_bool_false (by rw [hLive, hInB, hAl0]; rfl),
        ite_bool_false (b := false && Nat.blt 0 (len.toNat * 1) && !Mutability.beq a.mutability .mut) rfl]
    dsimp only
    rw [Nat.mul_one, ite_bool_false (by rw [hInit]; rfl)]

theorem refValidInMem_shared_of_u64SliceInv {m : MemoryState} {isMut : Bool}
    {p : PtrVal} {len : UInt64} {ws : List UInt64}
    (hInv : U64SliceInv m isMut p len ws) :
    refValidInMem m .shared (.slice tyU64) (.slicePtr p len) = .ok () := by
  let ⟨_, hTotLt, hNone, hSome⟩ := hInv
  unfold refValidInMem
  dsimp only
  rw [ite_bool_false (rfl : (!isSizedNoRefV2Ty tyU64 && !isOwnedDataTyV2 tyU64) = false),
      show layoutOfTyV2 tyU64 = some ⟨8, 3⟩ from rfl]
  dsimp only
  rw [show Mutability.beq .shared .mut = false from rfl]
  have hSc : sliceFromRawPartsCheck m false 8 3 p len = .ok (.slicePtr p len) := by
    unfold sliceFromRawPartsCheck sliceRefRawCheck
    have hTot : Nat.blt (len.toNat * 8) isizeMaxBytes = true := blt_true_of_lt hTotLt
    rw [ite_bool_false (b := !Nat.blt (len.toNat * 8) isizeMaxBytes) (by rw [hTot]; rfl)]
    cases hAid : p.allocId with
    | none =>
      let ⟨hNz, hL0, hMod8, _⟩ := hNone hAid
      dsimp only
      have hNzB : Nat.beq p.offsetBytes.toNat 0 = false := by
        cases h : Nat.beq p.offsetBytes.toNat 0 with
        | false => rfl | true => exact False.elim (hNz (Nat.eq_of_beq_eq_true h))
      have hPos0 : Nat.blt 0 (len.toNat * 8) = false := by rw [hL0]; rfl
      have hMod : Nat.beq (Nat.mod p.offsetBytes.toNat (Nat.pow 2 3)) 0 = true := by
        change Nat.beq (p.offsetBytes.toNat % 8) 0 = true; rw [hMod8]; rfl
      rw [ite_bool_false (by rw [hNzB, hPos0]; rfl),
          ite_bool_false (by rw [hMod]; rfl)]
    | some aid =>
      let ⟨a, hFind, hLive, hBnd, _, hAl, _, hInit, _⟩ := hSome aid hAid
      dsimp only; rw [hFind]; dsimp only
      have hInB : isInBounds a p.offsetBytes.toNat (len.toNat * 8) = true := Nat.ble_eq_true_of_le hBnd
      rw [ite_bool_false (by rw [hLive, hInB, hAl]; rfl),
          ite_bool_false (b := false && Nat.blt 0 (len.toNat * 8) && !Mutability.beq a.mutability .mut) rfl]
      dsimp only
      rw [ite_bool_false (by rw [hInit]; rfl)]
  rw [hSc]

theorem refValidInMem_mut_of_byteSliceInv {m : MemoryState}
    {p : PtrVal} {len : UInt64} {bs : List UInt8}
    (hInv : ByteSliceInv m true p len bs) :
    refValidInMem m .mut (.slice tyU8) (.slicePtr p len) = .ok () := by
  let ⟨_, hLenLt, hNone, hSome⟩ := hInv
  apply refValidInMem_of_sliceCheck (v := .slicePtr p len)
  rw [show Mutability.beq .mut .mut = true from rfl]
  unfold sliceFromRawPartsCheck sliceRefRawCheck
  have hTot : Nat.blt (len.toNat * 1) isizeMaxBytes = true := by
    rw [Nat.mul_one]; exact blt_true_of_lt hLenLt
  rw [ite_bool_false (b := !Nat.blt (len.toNat * 1) isizeMaxBytes) (by rw [hTot]; rfl)]
  cases hAid : p.allocId with
  | none =>
    let ⟨hNz, hL0, _⟩ := hNone hAid
    dsimp only
    have hNzB : Nat.beq p.offsetBytes.toNat 0 = false := by
      cases h : Nat.beq p.offsetBytes.toNat 0 with
      | false => rfl | true => exact False.elim (hNz (Nat.eq_of_beq_eq_true h))
    have hPos0 : Nat.blt 0 (len.toNat * 1) = false := by rw [hL0]; rfl
    have hMod1 : Nat.beq (Nat.mod p.offsetBytes.toNat (Nat.pow 2 0)) 0 = true := by
      change Nat.beq (p.offsetBytes.toNat % 1) 0 = true; rw [Nat.mod_one]; rfl
    rw [ite_bool_false (by rw [hNzB, hPos0]; rfl),
        ite_bool_false (by rw [hMod1]; rfl)]
  | some aid =>
    let ⟨a, hFind, hLive, hBnd, _, hMutFn, hInit, _⟩ := hSome aid hAid
    dsimp only; rw [hFind]; dsimp only
    have hInB : isInBounds a p.offsetBytes.toNat (len.toNat * 1) = true := by
      unfold isInBounds; rw [Nat.mul_one]; exact Nat.ble_eq_true_of_le hBnd
    have hAl0 : isAligned a p.offsetBytes.toNat 0 = true := isAligned_zero a p.offsetBytes.toNat
    have hGuard2 : (true && Nat.blt 0 (len.toNat * 1) && !Mutability.beq a.mutability .mut) = false := by
      cases hZ : len.toNat with
      | zero => rfl
      | succ k =>
        rw [hMutFn rfl (by omega)]; dsimp only [Mutability.beq]
        cases Nat.blt 0 ((k + 1) * 1) <;> rfl
    rw [ite_bool_false (by rw [hLive, hInB, hAl0]; rfl), ite_bool_false hGuard2]
    dsimp only
    rw [Nat.mul_one, ite_bool_false (by rw [hInit]; rfl)]

theorem refValidInMem_mut_of_u64SliceInv {m : MemoryState}
    {p : PtrVal} {len : UInt64} {ws : List UInt64}
    (hInv : U64SliceInv m true p len ws) :
    refValidInMem m .mut (.slice tyU64) (.slicePtr p len) = .ok () := by
  let ⟨_, hTotLt, hNone, hSome⟩ := hInv
  unfold refValidInMem
  dsimp only
  rw [ite_bool_false (rfl : (!isSizedNoRefV2Ty tyU64 && !isOwnedDataTyV2 tyU64) = false),
      show layoutOfTyV2 tyU64 = some ⟨8, 3⟩ from rfl]
  dsimp only
  rw [show Mutability.beq .mut .mut = true from rfl]
  have hSc : sliceFromRawPartsCheck m true 8 3 p len = .ok (.slicePtr p len) := by
    unfold sliceFromRawPartsCheck sliceRefRawCheck
    have hTot : Nat.blt (len.toNat * 8) isizeMaxBytes = true := blt_true_of_lt hTotLt
    rw [ite_bool_false (b := !Nat.blt (len.toNat * 8) isizeMaxBytes) (by rw [hTot]; rfl)]
    cases hAid : p.allocId with
    | none =>
      let ⟨hNz, hL0, hMod8, _⟩ := hNone hAid
      dsimp only
      have hNzB : Nat.beq p.offsetBytes.toNat 0 = false := by
        cases h : Nat.beq p.offsetBytes.toNat 0 with
        | false => rfl | true => exact False.elim (hNz (Nat.eq_of_beq_eq_true h))
      have hPos0 : Nat.blt 0 (len.toNat * 8) = false := by rw [hL0]; rfl
      have hMod : Nat.beq (Nat.mod p.offsetBytes.toNat (Nat.pow 2 3)) 0 = true := by
        change Nat.beq (p.offsetBytes.toNat % 8) 0 = true; rw [hMod8]; rfl
      rw [ite_bool_false (by rw [hNzB, hPos0]; rfl),
          ite_bool_false (by rw [hMod]; rfl)]
    | some aid =>
      let ⟨a, hFind, hLive, hBnd, _, hAl, hMutFn, hInit, _⟩ := hSome aid hAid
      dsimp only; rw [hFind]; dsimp only
      have hInB : isInBounds a p.offsetBytes.toNat (len.toNat * 8) = true := Nat.ble_eq_true_of_le hBnd
      have hGuard2 : (true && Nat.blt 0 (len.toNat * 8) && !Mutability.beq a.mutability .mut) = false := by
        cases hZ : len.toNat with
        | zero => rfl
        | succ k =>
          rw [hMutFn rfl (by omega)]; dsimp only [Mutability.beq]
          cases Nat.blt 0 ((k + 1) * 8) <;> rfl
      rw [ite_bool_false (by rw [hLive, hInB, hAl]; rfl), ite_bool_false hGuard2]
      dsimp only
      rw [ite_bool_false (by rw [hInit]; rfl)]
  rw [hSc]

theorem byteSliceInv_elemPtr_load {m : MemoryState} {isMut : Bool}
    {p : PtrVal} {len : UInt64} {bs : List UInt8} {i : Nat}
    (hInv : ByteSliceInv m isMut p len bs) (hi : i < len.toNat) :
    ∃ aid, p.allocId = some aid ∧
      let ep : PtrVal := ⟨some aid, UInt64.ofNat (p.offsetBytes.toNat + i), .isize⟩
      ep.offsetBytes.toNat = p.offsetBytes.toNat + i ∧
      sliceElemAddrV2 m tyU8 p len.toNat [.constantIndex i (i + 1) false] =
        .ok (tyU8, aid, p.offsetBytes.toNat + i) ∧
      Nat.blt (p.offsetBytes.toNat + i) (Nat.pow 2 64) = true ∧
      valSliceDynElemPtr? m tyU8 (.slicePtr p len) (usizeVal i) = some (.ptr ep) ∧
      readMemPtrV2 m tyU8 ep = .ok (byteVal (listGetD bs i 0)) ∧
      valLoadMem? m tyU8 (.ptr ep) = some (byteVal (listGetD bs i 0)) := by
  let ⟨_, hLenLt, hNone, hSome⟩ := hInv
  cases hAid : p.allocId with
  | none =>
    let ⟨_, hL0, _⟩ := hNone hAid; omega
  | some aid =>
    let ⟨a, hFind, hLive, hBnd, hAllocLt, _, _, hLoad⟩ := hSome aid hAid
    have hOffLt64 : p.offsetBytes.toNat + i < Nat.pow 2 64 := by omega
    have hOffBlt : Nat.blt (p.offsetBytes.toNat + i) (Nat.pow 2 64) = true := blt_true_of_lt hOffLt64
    let ep : PtrVal := ⟨some aid, UInt64.ofNat (p.offsetBytes.toNat + i), .isize⟩
    have hEpOff : ep.offsetBytes.toNat = p.offsetBytes.toNat + i := toNat_uint64_ofNat_lt hOffLt64
    have hAddr : sliceElemAddrV2 m tyU8 p len.toNat [.constantIndex i (i + 1) false] =
        .ok (tyU8, aid, p.offsetBytes.toNat + i) := by
      unfold sliceElemAddrV2 constantIndexOffset projectMemoryLayoutV2
      rw [show layoutOfTyV2 tyU8 = some ⟨1, 0⟩ from rfl]
      dsimp only
      rw [ite_bool_false (b := !Nat.ble (i + 1) len.toNat) (by rw [Nat.ble_eq_true_of_le hi]; rfl),
          ite_bool_false (b := false) rfl,
          ite_bool_false (b := !Nat.blt i len.toNat) (by rw [blt_true_of_lt hi]; rfl)]
      dsimp only
      rw [hAid]; dsimp only; rw [hFind]; dsimp only
      rw [Nat.mul_one]
      have hInB : isInBounds a (p.offsetBytes.toNat + i) 1 = true := Nat.ble_eq_true_of_le (by omega)
      rw [ite_bool_false (by rw [hLive, hInB, isAligned_zero]; rfl), Nat.add_zero]
    have hDyn : valSliceDynElemPtr? m tyU8 (.slicePtr p len) (usizeVal i) = some (.ptr ep) := by
      unfold valSliceDynElemPtr? valSliceConstElemPtr?
      dsimp only [usizeVal]
      have hILt128 : i < Nat.pow 2 128 := Nat.lt_trans (by omega : i < Nat.pow 2 64) (by decide)
      rw [ite_bool_true (b := IntWidth.beq .isize .isize && !false) rfl,
          bv_toNat_ofNat_of_lt hILt128, hAddr]
      dsimp only
      rw [ite_bool_true hOffBlt]
    have hRead : readMemPtrV2 m tyU8 ep = .ok (byteVal (listGetD bs i 0)) := by
      unfold readMemPtrV2
      rw [ite_bool_false (b := isUnsizedTy tyU8) rfl,
          show layoutOfTyV2 tyU8 = some ⟨1, 0⟩ from rfl]
      dsimp only [ep]
      rw [hEpOff, hLoad i hi]
      dsimp only
      rw [ite_bool_false (b := isRefTy tyU8) rfl]
    exact ⟨aid, rfl, hEpOff, hAddr, hOffBlt, hDyn, hRead, by unfold valLoadMem?; dsimp only; rw [hRead]⟩

theorem u64SliceInv_elemPtr_load {m : MemoryState} {isMut : Bool}
    {p : PtrVal} {len : UInt64} {ws : List UInt64} {i : Nat}
    (hInv : U64SliceInv m isMut p len ws) (hi : i < len.toNat) :
    ∃ aid, p.allocId = some aid ∧
      let ep : PtrVal := ⟨some aid, UInt64.ofNat (p.offsetBytes.toNat + 8 * i), .isize⟩
      ep.offsetBytes.toNat = p.offsetBytes.toNat + 8 * i ∧
      sliceElemAddrV2 m tyU64 p len.toNat [.constantIndex i (i + 1) false] =
        .ok (tyU64, aid, p.offsetBytes.toNat + 8 * i) ∧
      Nat.blt (p.offsetBytes.toNat + 8 * i) (Nat.pow 2 64) = true ∧
      valSliceDynElemPtr? m tyU64 (.slicePtr p len) (usizeVal i) = some (.ptr ep) ∧
      readMemPtrV2 m tyU64 ep = .ok (u64Val (listGetD ws i 0)) ∧
      valLoadMem? m tyU64 (.ptr ep) = some (u64Val (listGetD ws i 0)) := by
  let ⟨_, hTotLt, hNone, hSome⟩ := hInv
  cases hAid : p.allocId with
  | none =>
    let ⟨_, hL0, _, _⟩ := hNone hAid; omega
  | some aid =>
    let ⟨a, hFind, hLive, hBnd, hAllocLt, hAl, _, _, hLoad⟩ := hSome aid hAid
    have hOffLt64 : p.offsetBytes.toNat + 8 * i < Nat.pow 2 64 := by omega
    have hOffBlt : Nat.blt (p.offsetBytes.toNat + 8 * i) (Nat.pow 2 64) = true := blt_true_of_lt hOffLt64
    let ep : PtrVal := ⟨some aid, UInt64.ofNat (p.offsetBytes.toNat + 8 * i), .isize⟩
    have hEpOff : ep.offsetBytes.toNat = p.offsetBytes.toNat + 8 * i := toNat_uint64_ofNat_lt hOffLt64
    have hAlI : isAligned a (p.offsetBytes.toNat + 8 * i) 3 = true := by
      unfold isAligned at hAl ⊢
      have hP := (Bool.and_eq_true _ _).mp hAl
      have hM0 : p.offsetBytes.toNat % 8 = 0 := Nat.eq_of_beq_eq_true hP.2
      have hMI : (p.offsetBytes.toNat + 8 * i) % 8 = 0 := by omega
      rw [hP.1]; change true && Nat.beq ((p.offsetBytes.toNat + 8 * i) % 8) 0 = true; rw [hMI]; rfl
    have hAddr : sliceElemAddrV2 m tyU64 p len.toNat [.constantIndex i (i + 1) false] =
        .ok (tyU64, aid, p.offsetBytes.toNat + 8 * i) := by
      unfold sliceElemAddrV2 constantIndexOffset projectMemoryLayoutV2
      rw [show layoutOfTyV2 tyU64 = some ⟨8, 3⟩ from rfl]
      dsimp only
      rw [ite_bool_false (b := !Nat.ble (i + 1) len.toNat) (by rw [Nat.ble_eq_true_of_le hi]; rfl),
          ite_bool_false (b := false) rfl,
          ite_bool_false (b := !Nat.blt i len.toNat) (by rw [blt_true_of_lt hi]; rfl)]
      dsimp only
      rw [hAid]; dsimp only; rw [hFind]; dsimp only
      have hMul : i * 8 = 8 * i := Nat.mul_comm i 8
      rw [hMul]
      have hInB : isInBounds a (p.offsetBytes.toNat + 8 * i) 8 = true := Nat.ble_eq_true_of_le (by omega)
      rw [ite_bool_false (by rw [hLive, hInB, hAlI]; rfl), Nat.add_zero]
    have hDyn : valSliceDynElemPtr? m tyU64 (.slicePtr p len) (usizeVal i) = some (.ptr ep) := by
      unfold valSliceDynElemPtr? valSliceConstElemPtr?
      dsimp only [usizeVal]
      have hILt128 : i < Nat.pow 2 128 := Nat.lt_trans (by omega : i < Nat.pow 2 64) (by decide)
      rw [ite_bool_true (b := IntWidth.beq .isize .isize && !false) rfl,
          bv_toNat_ofNat_of_lt hILt128, hAddr]
      dsimp only
      rw [ite_bool_true hOffBlt]
    have hRead : readMemPtrV2 m tyU64 ep = .ok (u64Val (listGetD ws i 0)) := by
      unfold readMemPtrV2
      rw [ite_bool_false (b := isUnsizedTy tyU64) rfl,
          show layoutOfTyV2 tyU64 = some ⟨8, 3⟩ from rfl]
      dsimp only [ep]
      rw [hEpOff, hLoad i hi]
      dsimp only
      rw [ite_bool_false (b := isRefTy tyU64) rfl]
    exact ⟨aid, rfl, hEpOff, hAddr, hOffBlt, hDyn, hRead, by unfold valLoadMem?; dsimp only; rw [hRead]⟩

theorem byteSliceInv_store {m : MemoryState} {p : PtrVal} {len : UInt64} {bs : List UInt8}
    {i : Nat} (b : UInt8)
    (hInv : ByteSliceInv m true p len bs) (hi : i < len.toNat) :
    ∃ m' aid, p.allocId = some aid ∧
      let ep : PtrVal := ⟨some aid, UInt64.ofNat (p.offsetBytes.toNat + i), .isize⟩
      writeMemPtrV2 m tyU8 ep (byteVal b) = .ok m' ∧
      valStoreMem? m tyU8 (.ptr ep) (byteVal b) = some m' ∧
      m'.allocations.map Allocation.allocId = m.allocations.map Allocation.allocId ∧
      ByteSliceInv m' true p len (Spec.Model.listSet bs i b) ∧
      untouchedOutside ⟨m.allocations⟩ ⟨m'.allocations⟩ aid
        (p.offsetBytes.toNat + i) (p.offsetBytes.toNat + i + 1) ∧
      (∀ a0 a1, findAllocation aid m.allocations = some a0 →
        findAllocation aid m'.allocations = some a1 → a1.alignLog2 = a0.alignLog2) := by
  let ⟨hBsLen, hLenLt, hNone, hSome⟩ := hInv
  cases hAid : p.allocId with
  | none => let ⟨_, hL0, _⟩ := hNone hAid; omega
  | some aid =>
    let ⟨a, hFind, hLive, hBnd, hAllocLt, hMutFn, hInit, hLoad⟩ := hSome aid hAid
    have hMut : a.mutability = .mut := hMutFn rfl (by omega)
    have hOffLt64 : p.offsetBytes.toNat + i < Nat.pow 2 64 := by omega
    let ep : PtrVal := ⟨some aid, UInt64.ofNat (p.offsetBytes.toNat + i), .isize⟩
    have hEpOff : ep.offsetBytes.toNat = p.offsetBytes.toNat + i := toNat_uint64_ofNat_lt hOffLt64
    let encB : List AllocByte := [.init b none]
    have hEnc : encodeValV2 profileV2TargetEndian tyU8 (byteVal b) = .ok encB := by
      unfold encodeValV2
      rw [ite_bool_false (b := !checkValV2 (byteVal b) tyU8) (by rw [checkValV2_byteVal b]; rfl)]
      unfold encodeVal
      rw [ite_bool_false (b := !checkVal (byteVal b) tyU8) (by rw [show checkVal (byteVal b) tyU8 = true from checkValV2_byteVal b]; rfl)]
      dsimp only [profileV2TargetEndian, tyU8, byteVal, encodeUInt, leBytesOfNat, List.map]
      rw [bv_toNat_ofNat_of_lt (Nat.lt_trans (u8_toNat_lt b) (by decide))]
      change Except.ok [AllocByte.init (UInt8.ofNat (b.toNat % 256)) none] = Except.ok encB
      rw [Nat.mod_eq_of_lt (u8_toNat_lt b), uint8_ofNat_toNat_eq]
    have hWb := writeBytes_nonempty_ok_of_alloc (m := m) (place := ⟨aid, p.offsetBytes.toNat + i⟩)
      (alignLog2 := 0) (bytes := encB) (a := a)
      rfl hFind hLive hMut (Nat.ble_eq_true_of_le (by dsimp only [encB, List.length]; omega)) (isAligned_zero a _)
    let bytes' := a.bytes.take (p.offsetBytes.toNat + i) ++ encB ++ a.bytes.drop (p.offsetBytes.toNat + i + 1)
    let a' : Allocation := { a with bytes := bytes' }
    let m' : MemoryState := { m with allocations := replaceAllocation a' m.allocations }
    have hWbEq : writeBytes m ⟨aid, p.offsetBytes.toNat + i⟩ 0 encB = .ok m' := hWb
    have hStore : storeIndirectV2 m tyU8 ⟨aid, p.offsetBytes.toNat + i⟩ (byteVal b) = .ok m' := by
      unfold storeIndirectV2
      rw [show layoutOfTyV2 tyU8 = some ⟨1, 0⟩ from rfl]
      dsimp only
      rw [hEnc]; exact hWbEq
    have hWritePtr : writeMemPtrV2 m tyU8 ep (byteVal b) = .ok m' := by
      unfold writeMemPtrV2
      have hChk := checkValV2_byteVal b
      rw [ite_bool_false (b := isUnsizedTy tyU8 || !checkValV2 (byteVal b) tyU8) (by rw [hChk]; rfl)]
      rw [show layoutOfTyV2 tyU8 = some ⟨1, 0⟩ from rfl]
      dsimp only [ep]
      rw [hFind]; dsimp only
      rw [ite_bool_false (by rw [hLive, hMut]; rfl), hEpOff, hStore]
    let ⟨hIds, hUntouched⟩ := untouchedOutside_of_writeBytes hWbEq (Nat.le_refl _) (Nat.le_refl _)
    have hIdEq : a'.allocId = aid := findAllocation_allocId (a := a) hFind
    have hFind' : findAllocation aid m'.allocations = some a' := by
      rw [← hIdEq]
      exact findAllocation_replaceAllocation_same m.allocations a a' (by rw [hIdEq]; exact hFind)
    have hLenBytes' : bytes'.length = a.bytes.length := listSplice_length (by dsimp only [encB, List.length]; omega)
    have hInit' : isSliceAllInit ((bytes'.drop p.offsetBytes.toNat).take len.toNat) = true := by
      rw [isSliceAllInit_iff_getElem]
      intro idx hIdx
      have hSLen : ((bytes'.drop p.offsetBytes.toNat).take len.toNat).length = len.toNat :=
        list_drop_take_len p.offsetBytes.toNat len.toNat bytes' (by rw [hLenBytes']; exact hBnd)
      rw [hSLen] at hIdx
      rw [getElem?_take_of_lt _ _ _ hIdx, getElem?_drop_eq]
      cases hEq : decide (idx = i) with
      | true =>
        have hI : idx = i := of_decide_eq_true hEq
        subst hI
        have hRdSame := readBytes_writeBytes_same hWbEq
        have hRd' := readBytes_ok_of_alloc (m := m') (place := ⟨aid, p.offsetBytes.toNat + idx⟩)
          (size := encB.length) (alignLog2 := 0) hFind' hLive
          (Nat.ble_eq_true_of_le (by dsimp only [encB, List.length]; rw [hLenBytes']; omega)) (isAligned_zero a' _)
        rw [hRd'] at hRdSame
        have hEqBs : ((bytes'.drop (p.offsetBytes.toNat + idx)).take encB.length) = encB :=
          Except.ok.inj hRdSame
        have h0 : Trusted.MirSemantics.getElem? ((bytes'.drop (p.offsetBytes.toNat + idx)).take 1) 0 =
            some (.init b none) := by rw [show (1 : Nat) = encB.length from rfl, hEqBs]; rfl
        rw [getElem?_take_of_lt _ _ _ (by decide), getElem?_drop_eq, Nat.add_zero] at h0
        exact ⟨b, none, h0⟩
      | false =>
        have hNe : idx ≠ i := of_decide_eq_false hEq
        let ⟨_, a1, hF1, _, _, hBytes⟩ := hUntouched a hFind
        rw [hFind'] at hF1; cases hF1
        rw [hBytes (p.offsetBytes.toNat + idx) (by omega) (by dsimp only [encB, List.length]; omega)]
        have hOld := (isSliceAllInit_iff_getElem _).mp hInit idx
          (by rw [list_drop_take_len p.offsetBytes.toNat len.toNat a.bytes hBnd]; exact hIdx)
        rw [getElem?_take_of_lt _ _ _ hIdx, getElem?_drop_eq] at hOld
        exact hOld
    have hLoad' : ∀ j, j < len.toNat →
        loadIndirectV2 m' tyU8 ⟨aid, p.offsetBytes.toNat + j⟩ =
          .ok (some (byteVal (listGetD (Spec.Model.listSet bs i b) j 0))) := by
      intro j hj
      cases hEq : decide (j = i) with
      | true =>
        have hJ : j = i := of_decide_eq_true hEq; subst hJ
        rw [listGetD_listSet_eq 0 bs j b (by rw [hBsLen]; exact hj)]
        have hDecEnc : decodeValV2 profileV2TargetEndian tyU8 encB = .ok (some (byteVal b)) := by
          let ⟨bs', hEnc', _, hDec'⟩ := decodeValV2_encodeValV2_int (w := .i8) (s := false) (checkValV2_byteVal b)
          have hEnc0 : encodeValV2 profileV2TargetEndian (.int .i8 false)
              (.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩) = .ok encB := hEnc
          rw [hEnc0] at hEnc'; cases hEnc'; exact hDec'
        rw [loadIndirectV2_storeIndirectV2_same (show layoutOfTyV2 tyU8 = some ⟨1, 0⟩ from rfl) hEnc rfl hStore]
        exact hDecEnc
      | false =>
        have hNe : j ≠ i := of_decide_eq_false hEq
        rw [listGetD_listSet_ne 0 bs i j b hNe]
        have hDisj : loadIndirectV2 m' tyU8 ⟨aid, p.offsetBytes.toNat + j⟩ =
            loadIndirectV2 m tyU8 ⟨aid, p.offsetBytes.toNat + j⟩ :=
          loadIndirectV2_storeIndirectV2_disjoint (show layoutOfTyV2 tyU8 = some ⟨1, 0⟩ from rfl) hEnc
            (by dsimp only [encB, List.length]; omega) hStore
        rw [hDisj]; exact hLoad j hj
    refine ⟨m', aid, rfl, hWritePtr, (by unfold valStoreMem?; dsimp only; rw [hWritePtr]), hIds, ?_, hUntouched, ?_⟩
    · refine ⟨(listSet_length_m bs i b).trans hBsLen, hLenLt,
        (fun h => by rw [hAid] at h; cases h), ?_⟩
      intro aid' hAid'; rw [hAid] at hAid'; cases hAid'
      exact ⟨a', hFind', hLive, by rw [hLenBytes']; exact hBnd,
        by rw [hLenBytes']; exact hAllocLt, hMutFn, hInit', hLoad'⟩
    · intro a0 a1 hF0 hF1
      rw [hFind] at hF0; cases hF0
      rw [hFind'] at hF1; cases hF1
      rfl

theorem u64SliceInv_store {m : MemoryState} {p : PtrVal} {len : UInt64} {ws : List UInt64}
    {i : Nat} (w : UInt64)
    (hInv : U64SliceInv m true p len ws) (hi : i < len.toNat) :
    ∃ m' aid, p.allocId = some aid ∧
      let ep : PtrVal := ⟨some aid, UInt64.ofNat (p.offsetBytes.toNat + 8 * i), .isize⟩
      writeMemPtrV2 m tyU64 ep (u64Val w) = .ok m' ∧
      valStoreMem? m tyU64 (.ptr ep) (u64Val w) = some m' ∧
      m'.allocations.map Allocation.allocId = m.allocations.map Allocation.allocId ∧
      U64SliceInv m' true p len (Spec.Model.listSet ws i w) ∧
      untouchedOutside ⟨m.allocations⟩ ⟨m'.allocations⟩ aid
        (p.offsetBytes.toNat + 8 * i) (p.offsetBytes.toNat + 8 * i + 8) := by
  let ⟨hWsLen, hTotLt, hNone, hSome⟩ := hInv
  cases hAid : p.allocId with
  | none => let ⟨_, hL0, _, _⟩ := hNone hAid; omega
  | some aid =>
    let ⟨a, hFind, hLive, hBnd, hAllocLt, hAl, hMutFn, hInit, hLoad⟩ := hSome aid hAid
    have hMut : a.mutability = .mut := hMutFn rfl (by omega)
    have hOffLt64 : p.offsetBytes.toNat + 8 * i < Nat.pow 2 64 := by omega
    let ep : PtrVal := ⟨some aid, UInt64.ofNat (p.offsetBytes.toNat + 8 * i), .isize⟩
    have hEpOff : ep.offsetBytes.toNat = p.offsetBytes.toNat + 8 * i := toNat_uint64_ofNat_lt hOffLt64
    have hAlI : isAligned a (p.offsetBytes.toNat + 8 * i) 3 = true := by
      unfold isAligned at hAl ⊢
      have hP := (Bool.and_eq_true _ _).mp hAl
      have hM0 : p.offsetBytes.toNat % 8 = 0 := Nat.eq_of_beq_eq_true hP.2
      have hMI : (p.offsetBytes.toNat + 8 * i) % 8 = 0 := by omega
      rw [hP.1]; change true && Nat.beq ((p.offsetBytes.toNat + 8 * i) % 8) 0 = true; rw [hMI]; rfl
    let encW : List AllocByte := (leBytesOfNat 8 w.toNat).map (fun x => .init x none)
    have hEncLen : encW.length = 8 := by
      have hM : ∀ (xs : List UInt8), (xs.map (fun x => AllocByte.init x none)).length = xs.length := by
        intro xs; induction xs with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ ih
      exact (hM _).trans (leBytesOfNat_length 8 w.toNat)
    have hEncInit : isSliceAllInit encW = true := by
      have hM : ∀ xs : List UInt8, isSliceAllInit (xs.map (fun x => AllocByte.init x none)) = true := by
        intro xs; induction xs with | nil => rfl | cons _ _ ih => exact ih
      exact hM _
    have hEnc : encodeValV2 profileV2TargetEndian tyU64 (u64Val w) = .ok encW := by
      unfold encodeValV2
      rw [ite_bool_false (b := !checkValV2 (u64Val w) tyU64) (by rw [checkValV2_u64Val w]; rfl)]
      unfold encodeVal
      rw [ite_bool_false (b := !checkVal (u64Val w) tyU64) (by rw [show checkVal (u64Val w) tyU64 = true from checkValV2_u64Val w]; rfl)]
      dsimp only [profileV2TargetEndian, tyU64, u64Val, encodeUInt]
      rw [bv_toNat_ofNat_of_lt (Nat.lt_trans (u64_toNat_lt w) (by decide))]
      rfl
    have hWb := writeBytes_nonempty_ok_of_alloc (m := m) (place := ⟨aid, p.offsetBytes.toNat + 8 * i⟩)
      (alignLog2 := 3) (bytes := encW) (a := a)
      (by rw [hEncLen]; rfl) hFind hLive hMut (Nat.ble_eq_true_of_le (by dsimp only; rw [hEncLen]; omega)) hAlI
    let bytes' := a.bytes.take (p.offsetBytes.toNat + 8 * i) ++ encW ++
      a.bytes.drop (p.offsetBytes.toNat + 8 * i + encW.length)
    let a' : Allocation := { a with bytes := bytes' }
    let m' : MemoryState := { m with allocations := replaceAllocation a' m.allocations }
    have hWbEq : writeBytes m ⟨aid, p.offsetBytes.toNat + 8 * i⟩ 3 encW = .ok m' := hWb
    have hStore : storeIndirectV2 m tyU64 ⟨aid, p.offsetBytes.toNat + 8 * i⟩ (u64Val w) = .ok m' := by
      unfold storeIndirectV2
      rw [show layoutOfTyV2 tyU64 = some ⟨8, 3⟩ from rfl]
      dsimp only
      rw [hEnc]; exact hWbEq
    have hWritePtr : writeMemPtrV2 m tyU64 ep (u64Val w) = .ok m' := by
      unfold writeMemPtrV2
      have hChk := checkValV2_u64Val w
      rw [ite_bool_false (b := isUnsizedTy tyU64 || !checkValV2 (u64Val w) tyU64) (by rw [hChk]; rfl)]
      rw [show layoutOfTyV2 tyU64 = some ⟨8, 3⟩ from rfl]
      dsimp only [ep]
      rw [hFind]; dsimp only
      rw [ite_bool_false (by rw [hLive, hMut]; rfl), hEpOff, hStore]
    let ⟨hIds, hUntouched⟩ := untouchedOutside_of_writeBytes
      (lo := p.offsetBytes.toNat + 8 * i) (hi := p.offsetBytes.toNat + 8 * i + 8)
      hWbEq (Nat.le_refl _) (by rw [hEncLen]; exact Nat.le_refl _)
    have hIdEq : a'.allocId = aid := findAllocation_allocId (a := a) hFind
    have hFind' : findAllocation aid m'.allocations = some a' := by
      rw [← hIdEq]
      exact findAllocation_replaceAllocation_same m.allocations a a' (by rw [hIdEq]; exact hFind)
    have hLenBytes' : bytes'.length = a.bytes.length := listSplice_length (by rw [hEncLen]; omega)
    have hInit' : isSliceAllInit ((bytes'.drop p.offsetBytes.toNat).take (len.toNat * 8)) = true := by
      rw [isSliceAllInit_iff_getElem]
      intro idx hIdx
      have hSLen : ((bytes'.drop p.offsetBytes.toNat).take (len.toNat * 8)).length = len.toNat * 8 :=
        list_drop_take_len p.offsetBytes.toNat (len.toNat * 8) bytes' (by rw [hLenBytes']; exact hBnd)
      rw [hSLen] at hIdx
      rw [getElem?_take_of_lt _ _ _ hIdx, getElem?_drop_eq]
      cases hIn : decide (8 * i ≤ idx ∧ idx < 8 * i + 8) with
      | true =>
        have hRange : 8 * i ≤ idx ∧ idx < 8 * i + 8 := of_decide_eq_true hIn
        have hRdSame := readBytes_writeBytes_same hWbEq
        have hRd' := readBytes_ok_of_alloc (m := m') (place := ⟨aid, p.offsetBytes.toNat + 8 * i⟩)
          (size := encW.length) (alignLog2 := 3) hFind' hLive
          (Nat.ble_eq_true_of_le (by dsimp only; rw [hLenBytes', hEncLen]; omega)) hAlI
        rw [hRd'] at hRdSame
        have hEqBs : ((bytes'.drop (p.offsetBytes.toNat + 8 * i)).take encW.length) = encW :=
          Except.ok.inj hRdSame
        have hK : idx - 8 * i < encW.length := by rw [hEncLen]; omega
        let ⟨bx, px, hGet⟩ := (isSliceAllInit_iff_getElem encW).mp hEncInit (idx - 8 * i) hK
        rw [← hEqBs, getElem?_take_of_lt _ _ _ hK, getElem?_drop_eq] at hGet
        have hOffEq : p.offsetBytes.toNat + 8 * i + (idx - 8 * i) = p.offsetBytes.toNat + idx := by omega
        rw [hOffEq] at hGet
        exact ⟨bx, px, hGet⟩
      | false =>
        have hOut : ¬ (8 * i ≤ idx ∧ idx < 8 * i + 8) := of_decide_eq_false hIn
        let ⟨_, a1, hF1, _, _, hBytes⟩ := hUntouched a hFind
        rw [hFind'] at hF1; cases hF1
        rw [hBytes (p.offsetBytes.toNat + idx) (by omega) (by omega)]
        have hOld := (isSliceAllInit_iff_getElem _).mp hInit idx
          (by rw [list_drop_take_len p.offsetBytes.toNat (len.toNat * 8) a.bytes hBnd]; exact hIdx)
        rw [getElem?_take_of_lt _ _ _ hIdx, getElem?_drop_eq] at hOld
        exact hOld
    have hLoad' : ∀ j, j < len.toNat →
        loadIndirectV2 m' tyU64 ⟨aid, p.offsetBytes.toNat + 8 * j⟩ =
          .ok (some (u64Val (listGetD (Spec.Model.listSet ws i w) j 0))) := by
      intro j hj
      cases hEq : decide (j = i) with
      | true =>
        have hJ : j = i := of_decide_eq_true hEq; subst hJ
        rw [listGetD_listSet_eq 0 ws j w (by rw [hWsLen]; exact hj)]
        have hDecEnc : decodeValV2 profileV2TargetEndian tyU64 encW = .ok (some (u64Val w)) := by
          let ⟨bs', hEnc', _, hDec'⟩ := decodeValV2_encodeValV2_int (w := .i64) (s := false) (checkValV2_u64Val w)
          have hEnc0 : encodeValV2 profileV2TargetEndian (.int .i64 false)
              (.scalar ⟨.i64, false, BitVec.ofNat 128 w.toNat⟩) = .ok encW := hEnc
          rw [hEnc0] at hEnc'; cases hEnc'; exact hDec'
        rw [loadIndirectV2_storeIndirectV2_same (show layoutOfTyV2 tyU64 = some ⟨8, 3⟩ from rfl) hEnc hEncLen hStore]
        exact hDecEnc
      | false =>
        have hNe : j ≠ i := of_decide_eq_false hEq
        rw [listGetD_listSet_ne 0 ws i j w hNe]
        have hDisj : loadIndirectV2 m' tyU64 ⟨aid, p.offsetBytes.toNat + 8 * j⟩ =
            loadIndirectV2 m tyU64 ⟨aid, p.offsetBytes.toNat + 8 * j⟩ :=
          loadIndirectV2_storeIndirectV2_disjoint (show layoutOfTyV2 tyU64 = some ⟨8, 3⟩ from rfl) hEnc
            (by dsimp only; rw [hEncLen]; omega) hStore
        rw [hDisj]; exact hLoad j hj
    refine ⟨m', aid, rfl, hWritePtr, (by unfold valStoreMem?; dsimp only; rw [hWritePtr]), hIds, ?_, hUntouched⟩
    refine ⟨(listSet_length_m ws i w).trans hWsLen, hTotLt,
      (fun h => by rw [hAid] at h; cases h), ?_⟩
    intro aid' hAid'; rw [hAid] at hAid'; cases hAid'
    exact ⟨a', hFind', hLive, by rw [hLenBytes']; exact hBnd,
      by rw [hLenBytes']; exact hAllocLt, hAl, hMutFn, hInit', hLoad'⟩

theorem byteSliceInv_of_untouched_shared {m0 m1 : MemoryState} {wAid wLo wHi : Nat}
    {p : PtrVal} {len : UInt64} {bs : List UInt8}
    (hInv : ByteSliceInv m0 false p len bs)
    (hU : untouchedOutside ⟨m0.allocations⟩ ⟨m1.allocations⟩ wAid wLo wHi)
    (hWFind : ∃ aw, findAllocation wAid m0.allocations = some aw)
    (hDisj : ∀ rAid, p.allocId = some rAid → 0 < len.toNat →
      rAid ≠ wAid ∨ wHi ≤ p.offsetBytes.toNat ∨ p.offsetBytes.toNat + len.toNat ≤ wLo) :
    ByteSliceInv m1 false p len bs := by
  let ⟨aw, hAw⟩ := hWFind
  let ⟨hOther, aw1, hAw1, hAwLive, hAwLen, hAwBytes⟩ := hU aw hAw
  let ⟨hBsLen, hLenLt, hNone, hSome⟩ := hInv
  refine ⟨hBsLen, hLenLt, hNone, ?_⟩
  intro rAid hRAid
  let ⟨a0, hFind0, hLive0, hBnd0, hAllocLt0, _, hInit0, hLoad0⟩ := hSome rAid hRAid
  cases hSame : decide (rAid = wAid) with
  | false =>
    have hNe : rAid ≠ wAid := of_decide_eq_false hSame
    have hFind1 : findAllocation rAid m1.allocations = some a0 := by
      rw [hOther rAid hNe, hFind0]
    refine ⟨a0, hFind1, hLive0, hBnd0, hAllocLt0, (fun h => by cases h), hInit0, ?_⟩
    intro i hi
    have hL := hLoad0 i hi
    unfold loadIndirectV2 readBytes at hL ⊢
    rw [show layoutOfTyV2 tyU8 = some ⟨1, 0⟩ from rfl] at hL ⊢
    dsimp only at hL ⊢
    rw [hFind0] at hL; rw [hFind1]; exact hL
  | true =>
    have hEqId : rAid = wAid := of_decide_eq_true hSame; subst hEqId
    rw [hFind0] at hAw
    have hEqA : a0 = aw := Option.some.inj hAw
    subst hEqA
    have hSliceEq : (aw1.bytes.drop p.offsetBytes.toNat).take len.toNat =
        (a0.bytes.drop p.offsetBytes.toNat).take len.toNat := by
      cases hZ : len.toNat with
      | zero => rfl
      | succ k =>
        have hPos : 0 < len.toNat := by omega
        have hD := hDisj rAid hRAid hPos
        rw [← hZ]
        apply drop_take_eq_of_getElem (by rw [hAwLen]; exact hBnd0) hBnd0
        intro i hi
        exact hAwBytes (p.offsetBytes.toNat + i) (by omega)
          (by cases hD with | inl h => exact False.elim (h rfl) | inr h => omega)
    refine ⟨aw1, hAw1, (by rw [hAwLive, hLive0]), (by rw [hAwLen]; exact hBnd0),
      (by rw [hAwLen]; exact hAllocLt0), (fun h => by cases h), (by rw [hSliceEq]; exact hInit0), ?_⟩
    intro i hi
    have hD := hDisj rAid hRAid (by omega)
    have hElemEq : (aw1.bytes.drop (p.offsetBytes.toNat + i)).take 1 =
        (a0.bytes.drop (p.offsetBytes.toNat + i)).take 1 := by
      apply drop_take_eq_of_getElem (by rw [hAwLen]; omega) (by omega)
      intro k hk
      exact hAwBytes (p.offsetBytes.toNat + i + k) (by omega)
        (by cases hD with | inl h => exact False.elim (h rfl) | inr h => omega)
    have hL := hLoad0 i hi
    unfold loadIndirectV2 at hL ⊢
    rw [show layoutOfTyV2 tyU8 = some ⟨1, 0⟩ from rfl] at hL ⊢
    dsimp only at hL ⊢
    rw [readBytes_ok_of_alloc hFind0 hLive0 (Nat.ble_eq_true_of_le (by dsimp only; omega)) (isAligned_zero a0 _)] at hL
    rw [readBytes_ok_of_alloc hAw1 (by rw [hAwLive, hLive0])
        (Nat.ble_eq_true_of_le (by dsimp only; rw [hAwLen]; omega)) (isAligned_zero aw1 _), hElemEq]
    exact hL

theorem u64SliceInv_of_untouched_shared {m0 m1 : MemoryState} {wAid wLo wHi : Nat}
    {p : PtrVal} {len : UInt64} {ws : List UInt64}
    (hInv : U64SliceInv m0 false p len ws)
    (hU : untouchedOutside ⟨m0.allocations⟩ ⟨m1.allocations⟩ wAid wLo wHi)
    (hWFind : ∃ aw, findAllocation wAid m0.allocations = some aw)
    (hAlEq : ∀ a0 a1, findAllocation wAid m0.allocations = some a0 →
      findAllocation wAid m1.allocations = some a1 → a1.alignLog2 = a0.alignLog2)
    (hDisj : ∀ rAid, p.allocId = some rAid → 0 < len.toNat →
      rAid ≠ wAid ∨ wHi ≤ p.offsetBytes.toNat ∨ p.offsetBytes.toNat + len.toNat * 8 ≤ wLo) :
    U64SliceInv m1 false p len ws := by
  let ⟨aw, hAw⟩ := hWFind
  let ⟨hOther, aw1, hAw1, hAwLive, hAwLen, hAwBytes⟩ := hU aw hAw
  let ⟨hWsLen, hTotLt, hNone, hSome⟩ := hInv
  refine ⟨hWsLen, hTotLt, hNone, ?_⟩
  intro rAid hRAid
  let ⟨a0, hFind0, hLive0, hBnd0, hAllocLt0, hAl0, _, hInit0, hLoad0⟩ := hSome rAid hRAid
  cases hSame : decide (rAid = wAid) with
  | false =>
    have hNe : rAid ≠ wAid := of_decide_eq_false hSame
    have hFind1 : findAllocation rAid m1.allocations = some a0 := by
      rw [hOther rAid hNe, hFind0]
    refine ⟨a0, hFind1, hLive0, hBnd0, hAllocLt0, hAl0, (fun h => by cases h), hInit0, ?_⟩
    intro i hi
    have hL := hLoad0 i hi
    unfold loadIndirectV2 readBytes at hL ⊢
    rw [show layoutOfTyV2 tyU64 = some ⟨8, 3⟩ from rfl] at hL ⊢
    dsimp only at hL ⊢
    rw [hFind0] at hL; rw [hFind1]; exact hL
  | true =>
    have hEqId : rAid = wAid := of_decide_eq_true hSame; subst hEqId
    rw [hFind0] at hAw
    have hEqA : a0 = aw := Option.some.inj hAw
    subst hEqA
    have hAl1 : isAligned aw1 p.offsetBytes.toNat 3 = true := by
      unfold isAligned at hAl0 ⊢; rw [hAlEq a0 aw1 hFind0 hAw1]; exact hAl0
    have hSliceEq : (aw1.bytes.drop p.offsetBytes.toNat).take (len.toNat * 8) =
        (a0.bytes.drop p.offsetBytes.toNat).take (len.toNat * 8) := by
      cases hZ : len.toNat with
      | zero => rfl
      | succ k =>
        have hPos : 0 < len.toNat := by omega
        have hD := hDisj rAid hRAid hPos
        rw [← hZ]
        apply drop_take_eq_of_getElem (by rw [hAwLen]; exact hBnd0) hBnd0
        intro i hi
        exact hAwBytes (p.offsetBytes.toNat + i) (by omega)
          (by cases hD with | inl h => exact False.elim (h rfl) | inr h => omega)
    refine ⟨aw1, hAw1, (by rw [hAwLive, hLive0]), (by rw [hAwLen]; exact hBnd0),
      (by rw [hAwLen]; exact hAllocLt0), hAl1, (fun h => by cases h), (by rw [hSliceEq]; exact hInit0), ?_⟩
    intro i hi
    have hD := hDisj rAid hRAid (by omega)
    have hElemEq : (aw1.bytes.drop (p.offsetBytes.toNat + 8 * i)).take 8 =
        (a0.bytes.drop (p.offsetBytes.toNat + 8 * i)).take 8 := by
      apply drop_take_eq_of_getElem (by rw [hAwLen]; omega) (by omega)
      intro k hk
      exact hAwBytes (p.offsetBytes.toNat + 8 * i + k) (by omega)
        (by cases hD with | inl h => exact False.elim (h rfl) | inr h => omega)
    have hAl0I : isAligned a0 (p.offsetBytes.toNat + 8 * i) 3 = true := by
      unfold isAligned at hAl0 ⊢
      have hP := (Bool.and_eq_true _ _).mp hAl0
      have hM0 : p.offsetBytes.toNat % 8 = 0 := Nat.eq_of_beq_eq_true hP.2
      have hMI : (p.offsetBytes.toNat + 8 * i) % 8 = 0 := by omega
      rw [hP.1]; change true && Nat.beq ((p.offsetBytes.toNat + 8 * i) % 8) 0 = true; rw [hMI]; rfl
    have hAl1I : isAligned aw1 (p.offsetBytes.toNat + 8 * i) 3 = true := by
      unfold isAligned at hAl0I ⊢; rw [hAlEq a0 aw1 hFind0 hAw1]; exact hAl0I
    have hL := hLoad0 i hi
    unfold loadIndirectV2 at hL ⊢
    rw [show layoutOfTyV2 tyU64 = some ⟨8, 3⟩ from rfl] at hL ⊢
    dsimp only at hL ⊢
    rw [readBytes_ok_of_alloc hFind0 hLive0 (Nat.ble_eq_true_of_le (by dsimp only; omega)) hAl0I] at hL
    rw [readBytes_ok_of_alloc hAw1 (by rw [hAwLive, hLive0])
        (Nat.ble_eq_true_of_le (by dsimp only; rw [hAwLen]; omega)) hAl1I, hElemEq]
    exact hL

theorem spanDisjoint_mut_shared_inv {aid1 aid2 off1 off2 n1 n2 : Nat}
    (hSp : spanDisjoint (true, aid1, off1, n1) (false, aid2, off2, n2) = true)
    (h1 : 0 < n1) (h2 : 0 < n2) :
    aid1 ≠ aid2 ∨ off1 + n1 ≤ off2 ∨ off2 + n2 ≤ off1 := by
  unfold spanDisjoint at hSp
  dsimp only at hSp
  have hn1 : Nat.beq n1 0 = false := by cases n1 with | zero => cases h1 | succ _ => rfl
  have hn2 : Nat.beq n2 0 = false := by cases n2 with | zero => cases h2 | succ _ => rfl
  rw [hn1, hn2] at hSp
  cases hEq : Nat.beq aid1 aid2 with
  | false =>
    left; intro heq; subst heq; rw [Nat.beq_refl] at hEq; cases hEq
  | true =>
    right
    rw [hEq] at hSp
    cases hL : Nat.ble (off1 + n1) off2 with
    | true => exact Or.inl (Nat.le_of_ble_eq_true hL)
    | false =>
      rw [hL] at hSp
      exact Or.inr (Nat.le_of_ble_eq_true hSp)

/-! ### Single-Pass Path-Sensitive Tree Summary (`symTreeSummaryAt`) -/

private theorem symObligationsHold_of_all {args : List Val} {base : MemoryState}
    {chk : SymObligationV2 → Bool}
    (hChk : ∀ o, chk o = true → symObligationHoldsV2From args base o) :
    ∀ obs : List SymObligationV2, obs.all chk = true → symObligationsHoldV2From args base obs
  | [], _ => trivial
  | o :: rest, hAll => by
    unfold List.all at hAll
    have hP := (Bool.and_eq_true _ _).mp hAll
    exact ⟨hChk o hP.1, symObligationsHold_of_all hChk rest hP.2⟩

/-- Strip `obs` lists from a `SymTreeV2` (used in `symTreeSummaryAt`). -/
noncomputable def symTreeStripObs : SymTreeV2 → SymTreeV2 :=
  @SymTreeV2.rec
    (fun _ => SymTreeV2)
    (fun _ => SymSwitchBranchesV2)
    (fun rt v _ m => .ret rt v [] m)
    (fun c _ _ _ f t => .splitBool c [] f t)
    (fun w s d _ _ bs => .splitInt w s d [] bs)
    (fun c e _ _ n => .assertGuard c e [] n)
    (fun bb fr _ => .cutBlock bb fr [])
    (fun cal as d t fr _ => .cutCall cal as d t fr [])
    (fun _ o => .nil o)
    (fun cb _ _ tr rs => .cons cb tr rs)

/-- Check all `obs` in a `SymTreeV2` using a path-sensitive checker
(`path` records the `Bool` decisions of enclosing `splitBool` nodes). -/
noncomputable def symTreeCheckObsAt (chk : List Bool → SymObligationV2 → Bool) :
    SymTreeV2 → List Bool → Bool :=
  @SymTreeV2.rec
    (fun _ => List Bool → Bool)
    (fun _ => List Bool → Bool)
    (fun _ _ obs _ path => obs.all (chk path))
    (fun _ obs _ _ ihF ihT path =>
      obs.all (chk path) && ihF (path ++ [false]) && ihT (path ++ [true]))
    (fun _ _ _ _ _ _ _ => false)
    (fun _ _ obs _ ihN path => obs.all (chk path) && ihN path)
    (fun _ _ obs path => obs.all (chk path))
    (fun _ _ _ _ _ obs path => obs.all (chk path))
    (fun _ _ _ => false)
    (fun _ _ _ _ _ _ => false)

/-- Single-pass tree summary: evaluates `symExecTreeV2` / `symExecFromCutStepV2`
once, checks all obligations along their branch paths, and strips `obs` to `[]`. -/
noncomputable def symTreeSummaryAt (chk : List Bool → SymObligationV2 → Bool)
    (res : Except SymErrV2 SymTreeV2) : Option (Bool × SymTreeV2) :=
  match res with
  | .ok t => some (symTreeCheckObsAt chk t [], symTreeStripObs t)
  | .error _ => none

/-- Stripped path-aware verification condition matching `SymTreeHoldsV2From`
with `obs` replaced by `H path`. -/
def SymTreeHoldsPath (_p : Program) (q : Query) (base : MemoryState)
    (post : TerminalOut → Prop)
    (onCutBlock : BasicBlockId → FrameState → MemoryState → Prop)
    (onCutCall : DefId → List Val → LocalId → BasicBlockId → FrameState → MemoryState → Prop)
    (H : List Bool → Prop) : SymTreeV2 → List Bool → Prop :=
  @SymTreeV2.rec
    (fun _ => List Bool → Prop)
    (fun _ => List Bool → Prop)
    (fun retTy val _ mem path =>
      H path ∧
      ∃ (memEnd : MemoryState) (retVal : Val),
        mem.evalFrom q.args base = some memEnd ∧
        val.evalFrom q.args base = some retVal ∧
        refsValidInMem memEnd retTy retVal = true ∧
        spansPairwiseDisjoint (valueAccessSpans memEnd retTy retVal) = true ∧
        post (.returned ⟨retVal, extractCallerMemory q.callerMem memEnd⟩))
    (fun cond _ _ _ ihF ihT path =>
      H path ∧
      ∃ b : Bool,
        cond.evalFrom q.args base = some (.bool b) ∧
        (b = false → ihF (path ++ [false])) ∧
        (b = true → ihT (path ++ [true])))
    (fun _ _ _ _ _ _ _ => False)
    (fun cond expected _ _ ihN path =>
      H path ∧
      cond.evalFrom q.args base = some (.bool expected) ∧
      ihN path)
    (fun bb f _ path =>
      H path ∧
      ∃ (memState : MemoryState) (fr : FrameState),
        f.mem.evalFrom q.args base = some memState ∧
        f.concretizeFrom q.args base = some fr ∧
        onCutBlock bb fr memState)
    (fun callee argSvs dst tgt f _ path =>
      H path ∧
      ∃ (memState : MemoryState) (argVals : List Val) (fr : FrameState),
        f.mem.evalFrom q.args base = some memState ∧
        evalSymValsV2From q.args base argSvs = some argVals ∧
        f.concretizeFrom q.args base = some fr ∧
        onCutCall callee argVals dst tgt fr memState)
    (fun _ _ _ => False)
    (fun _ _ _ _ _ _ => False)

private theorem symTreeHolds_of_stripPath {p : Program} {q : Query} {base : MemoryState}
    {post : TerminalOut → Prop}
    {onCutBlock : BasicBlockId → FrameState → MemoryState → Prop}
    {onCutCall : DefId → List Val → LocalId → BasicBlockId → FrameState → MemoryState → Prop}
    {chk : List Bool → SymObligationV2 → Bool} {H : List Bool → Prop}
    (hObs : ∀ path o, H path → chk path o = true → symObligationHoldsV2From q.args base o) :
    ∀ (t : SymTreeV2) (path : List Bool),
      symTreeCheckObsAt chk t path = true →
      SymTreeHoldsPath p q base post onCutBlock onCutCall H (symTreeStripObs t) path →
      SymTreeHoldsV2From p q base post onCutBlock onCutCall t :=
  @SymTreeV2.rec
    (fun t => ∀ path,
      symTreeCheckObsAt chk t path = true →
      SymTreeHoldsPath p q base post onCutBlock onCutCall H (symTreeStripObs t) path →
      SymTreeHoldsV2From p q base post onCutBlock onCutCall t)
    (fun _ => True)
    (fun _ _ obs _ path hC hP =>
      ⟨symObligationsHold_of_all (hObs path · hP.1) obs hC, hP.2⟩)
    (fun _ obs _ _ ihF ihT path hC hP => by
      have h1 := (Bool.and_eq_true _ _).mp hC
      have h2 := (Bool.and_eq_true _ _).mp h1.1
      let ⟨hH, b, hEv, hF, hT⟩ := hP
      exact ⟨symObligationsHold_of_all (hObs path · hH) obs h2.1,
        b, hEv, fun hb => ihF (path ++ [false]) h2.2 (hF hb),
        fun hb => ihT (path ++ [true]) h1.2 (hT hb)⟩)
    (fun _ _ _ _ _ _ _ hC _ => by cases hC)
    (fun _ _ obs _ ihN path hC hP => by
      have h1 := (Bool.and_eq_true _ _).mp hC
      exact ⟨symObligationsHold_of_all (hObs path · hP.1) obs h1.1,
        hP.2.1, ihN path h1.2 hP.2.2⟩)
    (fun _ _ obs path hC hP =>
      ⟨symObligationsHold_of_all (hObs path · hP.1) obs hC, hP.2⟩)
    (fun _ _ _ _ _ obs path hC hP =>
      ⟨symObligationsHold_of_all (hObs path · hP.1) obs hC, hP.2⟩)
    (fun _ _ => trivial)
    (fun _ _ _ _ _ => trivial)

theorem symTreeSummaryAt_sound {p : Program} {q : Query} {base : MemoryState}
    {post : TerminalOut → Prop}
    {onCutBlock : BasicBlockId → FrameState → MemoryState → Prop}
    {onCutCall : DefId → List Val → LocalId → BasicBlockId → FrameState → MemoryState → Prop}
    {chk : List Bool → SymObligationV2 → Bool} {H : List Bool → Prop}
    {res : Except SymErrV2 SymTreeV2} {stripped : SymTreeV2}
    (hSum : symTreeSummaryAt chk res = some (true, stripped))
    (hObs : ∀ path o, H path → chk path o = true → symObligationHoldsV2From q.args base o)
    (hStripped : SymTreeHoldsPath p q base post onCutBlock onCutCall H stripped []) :
    ∃ t, res = .ok t ∧ SymTreeHoldsV2From p q base post onCutBlock onCutCall t := by
  cases res with
  | error _ => cases hSum
  | ok t =>
    dsimp only [symTreeSummaryAt] at hSum
    injection hSum with hP
    have hC : symTreeCheckObsAt chk t [] = true := congrArg Prod.fst hP
    have hS : symTreeStripObs t = stripped := congrArg Prod.snd hP
    rw [← hS] at hStripped
    exact ⟨t, rfl, symTreeHolds_of_stripPath hObs t [] hC hStripped⟩

end Proof.Common

end
