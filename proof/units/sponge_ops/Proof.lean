module
prelude
public import Expected
import Proof.Common

public section

/-!
# Proof: Keccak Sponge Absorption, Squeezing & Copying (`units/sponge_ops`)

Proves total correctness, memory safety, strict memory framing (`untouchedOutside`),
and exact functional equivalence to `Spec.Model` for all three bounded slice loops:
- `keccak::xor_block` (`Captured.body_0`)
- `keccak::squeeze_block_at` (`Captured.body_1`)
- `keccak::copy_into` (`Captured.body_2`)

Every proof uses modular single-iteration symbolic loop cuts (`symExecFromCutStepV2`)
combined with well-founded countdown induction (`wpLoopV2_countdown`), discharging
arbitrary slice lengths and offsets without unrolling.
-/

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Spec.Model
open Anneal.InitLemmas Anneal.MirWp Anneal.MirSymExec.V2 Anneal.LoopInvV2 Anneal.SccSharding
open Proof.Common

/-! ## Shared Loop, Slice & List Helpers -/

private theorem checkValV2_slice_u64_inv {reqMut : Mutability} {v : Val}
    (h : checkValV2 v (.ref reqMut (.slice tyU64)) = true) :
    ∃ ptr len, v = .slicePtr ptr len ∧ ptr.width = .isize := by
  cases v with
  | slicePtr ptr len =>
    refine ⟨ptr, len, rfl, ?_⟩
    change IntWidth.beq ptr.width .isize = true at h
    cases hw : ptr.width <;> rw [hw] at h <;> first | rfl | cases h
  | boxPtr _ ov => cases ov <;> cases h
  | optionVal ov => cases ov <;> cases h
  | _ => cases h

private theorem spanDisjoint_shared_mut_inv {aid1 aid2 off1 off2 n1 n2 : Nat}
    (hSp : spanDisjoint (false, aid1, off1, n1) (true, aid2, off2, n2) = true)
    (h1 : 0 < n1) (h2 : 0 < n2) :
    aid1 ≠ aid2 ∨ off2 + n2 ≤ off1 ∨ off1 + n1 ≤ off2 := by
  unfold spanDisjoint at hSp
  dsimp only at hSp
  have hn1 : Nat.beq n1 0 = false := by cases n1 with | zero => cases h1 | succ _ => rfl
  have hn2 : Nat.beq n2 0 = false := by cases n2 with | zero => cases h2 | succ _ => rfl
  rw [hn1, hn2] at hSp
  cases hId : Nat.beq aid1 aid2 with
  | false =>
    left; intro hEq; subst hEq; rw [Nat.beq_refl] at hId; cases hId
  | true =>
    rw [hId] at hSp
    change (Nat.ble (off1 + n1) off2 || Nat.ble (off2 + n2) off1) = true at hSp
    cases hA : Nat.ble (off1 + n1) off2 with
    | true => right; right; exact Nat.le_of_ble_eq_true hA
    | false =>
      rw [hA] at hSp
      right; left; exact Nat.le_of_ble_eq_true hSp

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
    | zero =>
      intro acc; rw [Nat.zero_add]; dsimp only [List.range.loop]
      induction acc with | nil => rfl | cons _ _ ih => change _ + 1 = _ + 1; rw [ih]
    | succ m ih =>
      intro acc; dsimp only [List.range.loop]; rw [ih (m :: acc)]; dsimp only [List.length]; omega
  have h0 := hGen n []
  dsimp only [List.length] at h0
  rw [Nat.add_zero] at h0; exact h0

private theorem concretizeLocalsV2From_binTreeOfList (args : List Val) (base : MemoryState) (xs : List SymSlotV2) :
    concretizeLocalsV2From args base (binTreeOfList xs) =
      Anneal.MirSymExec.V2.listMapOpt (SymSlotV2.concretizeFrom args base) xs := by
  unfold concretizeLocalsV2From
  rw [binTreeToListMapOpt_eq_listMapOpt, toList_binTreeOfList]

private theorem listMapOpt_congr {α β : Type} {f g : α → Option β} :
    ∀ {xs ys : List α},
      xs.length = ys.length →
      (∀ k, k < xs.length →
        match Trusted.MirSemantics.getElem? xs k, Trusted.MirSemantics.getElem? ys k with
        | some a, some b => f a = g b
        | _, _ => True) →
      Anneal.MirSymExec.V2.listMapOpt f xs = Anneal.MirSymExec.V2.listMapOpt g ys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | x :: xs, y :: ys, hLen, hEq => by
    have h0 : f x = g y := hEq 0 (Nat.succ_pos _)
    have hRest : Anneal.MirSymExec.V2.listMapOpt f xs = Anneal.MirSymExec.V2.listMapOpt g ys :=
      listMapOpt_congr (Nat.succ.inj hLen) (fun k hk => hEq (k + 1) (Nat.succ_lt_succ hk))
    have hL : Anneal.MirSymExec.V2.listMapOpt f (x :: xs) =
        (match f x with
         | none => none
         | some b =>
           match Anneal.MirSymExec.V2.listMapOpt f xs with
           | none => none
           | some bs => some (b :: bs)) := rfl
    have hR : Anneal.MirSymExec.V2.listMapOpt g (y :: ys) =
        (match g y with
         | none => none
         | some b =>
           match Anneal.MirSymExec.V2.listMapOpt g ys with
           | none => none
           | some bs => some (b :: bs)) := rfl
    rw [hL, hR, h0, hRest]

private theorem listMapOpt_exists {α β : Type} {f : α → Option β} :
    ∀ {xs : List α},
      (∀ k, k < xs.length →
        match Trusted.MirSemantics.getElem? xs k with
        | some a => ∃ b, f a = some b
        | none => True) →
      ∃ bs, Anneal.MirSymExec.V2.listMapOpt f xs = some bs
  | [], _ => ⟨[], rfl⟩
  | x :: xs, hAll => by
    let ⟨b, hb⟩ := hAll 0 (Nat.succ_pos _)
    let ⟨bs, hbs⟩ := listMapOpt_exists (fun k hk => hAll (k + 1) (Nat.succ_lt_succ hk))
    refine ⟨b :: bs, ?_⟩
    have hL : Anneal.MirSymExec.V2.listMapOpt f (x :: xs) =
        (match f x with
         | none => none
         | some b' =>
           match Anneal.MirSymExec.V2.listMapOpt f xs with
           | none => none
           | some bs' => some (b' :: bs')) := rfl
    rw [hL, hb, hbs]

private theorem nat_min_le_left (a b : Nat) : Nat.min a b ≤ a := by
  change (if a ≤ b then a else b) ≤ a
  cases h : decide (a ≤ b) with
  | true => rw [Proof.Common.ite_prop_true (of_decide_eq_true h)]; exact Nat.le_refl _
  | false => rw [Proof.Common.ite_prop_false (of_decide_eq_false h)]; have := of_decide_eq_false h; omega

private theorem nat_min_le_right (a b : Nat) : Nat.min a b ≤ b := by
  change (if a ≤ b then a else b) ≤ b
  cases h : decide (a ≤ b) with
  | true => rw [Proof.Common.ite_prop_true (of_decide_eq_true h)]; exact of_decide_eq_true h
  | false => rw [Proof.Common.ite_prop_false (of_decide_eq_false h)]; exact Nat.le_refl _

private theorem nat_min_ge_of_le {x a b : Nat} (ha : x ≤ a) (hb : x ≤ b) : x ≤ Nat.min a b := by
  change x ≤ (if a ≤ b then a else b)
  cases h : decide (a ≤ b) with
  | true => rw [Proof.Common.ite_prop_true (of_decide_eq_true h)]; exact ha
  | false => rw [Proof.Common.ite_prop_false (of_decide_eq_false h)]; exact hb

private theorem nat_lt_min_iff (x a b : Nat) : x < Nat.min a b ↔ x < a ∧ x < b :=
  ⟨fun h => ⟨Nat.lt_of_lt_of_le h (nat_min_le_left a b), Nat.lt_of_lt_of_le h (nat_min_le_right a b)⟩,
   fun ⟨ha, hb⟩ => nat_min_ge_of_le ha hb⟩

private theorem execOutcomeStateV2_extract {p : Program} {post : TerminalOut → Prop} :
    ∀ fuel s, execOutcomeStateV2 p post (fun _ => False) fuel s →
      ∃ out, post out ∧ execOutcomeStateV2 p (fun o => o = out) (fun _ => False) fuel s
  | 0, _, h => False.elim h
  | fuel + 1, s, h => by
    unfold execOutcomeStateV2 at h ⊢
    dsimp only at h ⊢
    cases hEv : evalStepV2 p s with
    | step s' =>
      rw [hEv] at h
      exact execOutcomeStateV2_extract fuel s' h
    | done out =>
      rw [hEv] at h
      exact ⟨out, h, rfl⟩
    | fault _ =>
      rw [hEv] at h
      exact False.elim h

private theorem exact_of_symCutLoop_countdown {p : Program} {defId : DefId}
    {body : Body} {q : Query} {cuts : SymCutConfigV2} {entryFuel n0 : Nat}
    {entryTree : SymTreeV2} {Inv : Nat → State → Prop} {Exit : State → Prop}
    {post : TerminalOut → Prop}
    {onCutBlock : BasicBlockId → FrameState → MemoryState → Prop}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 p body = true)
    (hValid : ValidEntryArgsV2 body q)
    (hNoRaw : tyListHasRawPtrV2 ((body.locals.drop 1).take body.argumentCount) = false)
    (hArgLen : ∀ k, k < body.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? q.args k = some v)
    (hExecEntry : symExecTreeV2 body cuts entryFuel (initSymFrameV2 defId body) [] = .ok entryTree)
    (hEntryBlock : ∀ bb fr memState, onCutBlock bb fr memState →
      Inv n0 (stateV2 fr q.callerMem memState) ∨ Exit (stateV2 fr q.callerMem memState))
    (hHoldsEntry : SymTreeHoldsV2 (entryProgForBody p defId) q post
      onCutBlock (fun _ _ _ _ _ _ => False) entryTree)
    (hBase : ∀ s, Inv 0 s → Exit s)
    (hStep : ∀ n s, Inv (n + 1) s →
      ∃ fStep, wpUntilOkV2 (entryProgForBody p defId) (fun s' => Inv n s' ∨ Exit s') post fStep s)
    (hExit : ∀ s, Exit s → RunsV2 (entryProgForBody p defId) post s) :
    ∃ out, post out ∧
      WellFormedV2 (entryProgForBody p defId) q ∧
      ¬ DivergesV2 (entryProgForBody p defId) q ∧
      BehaviorV2 (entryProgForBody p defId) q out ∧
      SatisfiesPostV2 (entryProgForBody p defId) q (fun o => o = out) := by
  let ⟨s0, f0, hInit, hWpEntry⟩ := symExecV2_entry_wpUntilOkV2
    (stop := fun s => Inv n0 s ∨ Exit s) hBody hAdm hValid hNoRaw hArgLen
    hExecEntry
    (fun bb fr ms h => ⟨0, wpUntilV2_stop (hEntryBlock bb fr ms h)⟩)
    (fun _ _ _ _ _ _ h => False.elim h)
    hHoldsEntry
  have hStopRuns : ∀ s', Inv n0 s' ∨ Exit s' → RunsV2 (entryProgForBody p defId) post s' := by
    intro s' hs'
    cases hs' with
    | inl hInv => exact wpUntilV2_to_runsV2 (wpLoopV2_countdown hBase hStep n0 s' hInv) hExit
    | inr hEx => exact hExit s' hEx
  let ⟨fuel, hExecP⟩ := wpUntilV2_to_runsV2 ⟨f0, hWpEntry⟩ hStopRuns
  let ⟨out, hPostOut, hExecExact⟩ := execOutcomeStateV2_extract fuel s0 hExecP
  have hProg : execProgV2 (entryProgForBody p defId) fuel q (fun o => o = out) := by
    unfold execProgV2; rw [hInit]; exact hExecExact
  let ⟨hSat, hNdiv, out', hBeh, hEq⟩ := wellFormed_and_spec_of_execV2_base
    (entryProgForBody p defId) q fuel (fun o => o = out) hProg
  subst hEq
  exact ⟨out', hPostOut, hSat.1, hNdiv, hBeh, hSat⟩

/-! ## Body 2: `keccak::copy_into` -/

private def copyPrefix (dst : List UInt8) (off : Nat) (src : List UInt8) : Nat → List UInt8
  | 0 => dst
  | k + 1 => Spec.Model.listSet (copyPrefix dst off src k) (off + k) (listGetD src k 0)

private theorem copyPrefix_len (dst : List UInt8) (off : Nat) (src : List UInt8) :
    ∀ k, (copyPrefix dst off src k).length = dst.length
  | 0 => rfl
  | k + 1 => (listSet_length_m _ _ _).trans (copyPrefix_len dst off src k)

private theorem copyPrefix_getD (dst : List UInt8) (off : Nat) (src : List UInt8) :
    ∀ k idx, idx < dst.length →
      listGetD (copyPrefix dst off src k) idx 0 =
        if off ≤ idx ∧ idx < off + k then listGetD src (idx - off) 0 else listGetD dst idx 0
  | 0, idx, _ => by rw [Nat.add_zero, Proof.Common.ite_prop_false (by omega)]; rfl
  | k + 1, idx, hIdx => by
    dsimp only [copyPrefix]
    cases hEq : decide (idx = off + k) with
    | true =>
      have hI : idx = off + k := of_decide_eq_true hEq
      subst hI
      rw [listGetD_listSet_eq 0 _ (off + k) _ (by rw [copyPrefix_len]; exact hIdx),
          Proof.Common.ite_prop_true (by omega)]
      have hSub : off + k - off = k := by omega
      rw [hSub]
    | false =>
      have hNe : idx ≠ off + k := of_decide_eq_false hEq
      rw [listGetD_listSet_ne 0 _ (off + k) idx _ hNe, copyPrefix_getD dst off src k idx hIdx]
      cases hIn : decide (off ≤ idx ∧ idx < off + k) with
      | true =>
        have hP := of_decide_eq_true hIn
        rw [Proof.Common.ite_prop_true hP, Proof.Common.ite_prop_true (by omega)]
      | false =>
        have hP := of_decide_eq_false hIn
        rw [Proof.Common.ite_prop_false hP, Proof.Common.ite_prop_false (by omega)]

private theorem copyPrefix_eq_specCopyInto (dst : List UInt8) (off : Nat) (src : List UInt8)
    (hLe : off ≤ dst.length) :
    copyPrefix dst off src (Nat.min src.length (dst.length - off)) = specCopyInto dst off src := by
  unfold specCopyInto
  rw [Proof.Common.ite_prop_true hLe]
  let n0 := Nat.min src.length (dst.length - off)
  have hN1 : n0 ≤ src.length := nat_min_le_left _ _
  have hN2 : n0 ≤ dst.length - off := nat_min_le_right _ _
  have hNLt : ∀ x, x < n0 ↔ x < src.length ∧ x < dst.length - off := fun x => nat_lt_min_iff x _ _
  let f : Nat → UInt8 := fun idx =>
    if (decide (off ≤ idx) && decide (idx - off < src.length)) = true then
      listGetD src (idx - off) 0
    else listGetD dst idx 0
  change copyPrefix dst off src n0 = (List.range dst.length).map f
  apply list_eq_of_len_getD 0 _ _ (by rw [copyPrefix_len, list_map_range_len])
  intro idx hIdx
  rw [copyPrefix_len] at hIdx
  rw [copyPrefix_getD dst off src n0 idx hIdx, listGetD_map_range 0 f dst.length idx hIdx]
  dsimp only [f]
  cases h1 : decide (off ≤ idx) with
  | false =>
    have h1' := of_decide_eq_false h1
    rw [Proof.Common.ite_prop_false (fun hp => h1' hp.1)]; rfl
  | true =>
    have h1' := of_decide_eq_true h1
    cases h2 : decide (idx - off < src.length) with
    | true =>
      have h2' := of_decide_eq_true h2
      have hSubLt : idx - off < n0 := (hNLt (idx - off)).mpr ⟨h2', by omega⟩
      have hIn : off ≤ idx ∧ idx < off + n0 := by omega
      rw [Proof.Common.ite_prop_true hIn]; rfl
    | false =>
      have h2' := of_decide_eq_false h2
      have hOut : ¬ (off ≤ idx ∧ idx < off + n0) := by omega
      rw [Proof.Common.ite_prop_false hOut]; rfl

private abbrev copyIntoArgTys : List MirTy :=
  [.ref .mut (.slice tyU8), tyUsize, .ref .shared (.slice tyU8)]

private abbrev copyIntoLoopArgTys : List MirTy :=
  [.ref .mut (.slice tyU8), tyUsize, .ref .shared (.slice tyU8), tyUsize]

private abbrev copyIntoCuts : SymCutConfigV2 := ⟨[4], [], []⟩

private abbrev copyIntoCutSlots (firstIter : Bool) (idxSv : SymValV2) : List SymSlotV2 :=
  [ .uninit .unit,                                                      -- 0
    .val (.arg 0),                                                      -- 1: dst
    .val (.arg 1),                                                      -- 2: offset
    .val (.arg 2),                                                      -- 3: src
    .uninit .bool,                                                      -- 4
    .dead, .dead, .dead,                                                -- 5, 6, 7
    .val (.binOp .sub (.sliceLen (.arg 0)) (.arg 1)),                   -- 8: avail
    .dead, .dead, .dead,                                                -- 9, 10, 11
    .val idxSv,                                                         -- 12: i
    match firstIter with | true => .uninit .unit | false => .val (.conc .unit), -- 13
    .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,      -- 14..22
    match firstIter with | true => .uninit tyUsize | false => .val (.sliceLen (.arg 2)), -- 23
    .uninit .bool,                                                      -- 24
    .dead, .dead, .dead,                                                -- 25, 26, 27
    .uninit (.rawPtr .shared (.slice tyU8)),                            -- 28
    match firstIter with | true => .uninit tyUsize | false => .val (.sliceLen (.arg 0)), -- 29
    .uninit .bool,                                                      -- 30
    .uninit .never,                                                     -- 31
    .dead,                                                              -- 32
    .uninit .never ]                                                    -- 33

private noncomputable def copyIntoCutFrame (firstIter : Bool) (idxSv : SymValV2) (mem : SymMemV2) : SymFrameV2 :=
  ⟨2, 4, 0, binTreeOfList (copyIntoCutSlots firstIter idxSv), mem⟩

private abbrev copyIntoSrcElemSv : SymValV2 :=
  .load .entry (.sliceDynElemPtr .entry tyU8 (.arg 2) (.arg 3)) tyU8

private abbrev copyIntoDstIdxSv : SymValV2 :=
  .binOp .add (.arg 1) (.arg 3)

private abbrev copyIntoStepMem : SymMemV2 :=
  .store .entry (.sliceDynElemPtr .entry tyU8 (.arg 0) copyIntoDstIdxSv) tyU8 copyIntoSrcElemSv

private noncomputable def copyIntoEntryTree : SymTreeV2 :=
  .splitBool (.binOp .le (.arg 1) (.sliceLen (.arg 0))) []
    (.ret .unit (.conc .unit) [] .entry)
    (.cutBlock 4 (copyIntoCutFrame true (.conc (usizeVal 0)) .entry) [])

private noncomputable def copyIntoStepTree : SymTreeV2 :=
  .splitBool (.binOp .lt (.arg 3) (.sliceLen (.arg 2))) []
    (.ret .unit (.conc .unit) [] .entry)
    (.splitBool (.binOp .lt (.arg 3) (.binOp .sub (.sliceLen (.arg 0)) (.arg 1))) []
      (.ret .unit (.conc .unit) [] .entry)
      (.assertGuard (.binOp .lt (.arg 3) (.sliceLen (.arg 2))) true []
        (.assertGuard (.binOp .lt copyIntoDstIdxSv (.sliceLen (.arg 0))) true []
          (.cutBlock 4 (copyIntoCutFrame false (.binOp .add (.arg 3) (.conc (usizeVal 1))) copyIntoStepMem) []))))

private noncomputable def copyIntoEntryObsChk (_path : List Bool) : SymObligationV2 → Bool
  | .reborrowValid .entry .shared (.slice (.int .i8 false)) (.arg 0) => true
  | .checkVal sv ty =>
    match symInferTy copyIntoArgTys sv with
    | some ty' => symTyCompat ty' ty
    | none => false
  | _ => false

private def isCopyIntoSrcElem : SymValV2 → Bool
  | .load .entry (.sliceDynElemPtr .entry (.int .i8 false) (.arg 2) (.arg 3)) (.int .i8 false) => true
  | _ => false

private def isCopyIntoDstIdx : SymValV2 → Bool
  | .binOp .add (.arg 1) (.arg 3) => true
  | _ => false

private noncomputable def copyIntoStepObsChk (path : List Bool) : SymObligationV2 → Bool
  | .reborrowValid .entry .shared (.slice (.int .i8 false)) (.arg 2) => true
  | .reborrowValid .entry .mut (.slice (.int .i8 false)) (.arg 0) => path == [true, true]
  | .sliceDynElemValid .entry (.int .i8 false) (.arg 2) (.arg 3) => path == [true, true]
  | .readable .entry (.sliceDynElemPtr .entry (.int .i8 false) (.arg 2) (.arg 3)) (.int .i8 false) =>
    path == [true, true]
  | .sliceDynElemValid .entry (.int .i8 false) (.arg 0) idx =>
    path == [true, true] && isCopyIntoDstIdx idx
  | .writable .entry (.sliceDynElemPtr .entry (.int .i8 false) (.arg 0) idx) (.int .i8 false) val =>
    path == [true, true] && isCopyIntoDstIdx idx && isCopyIntoSrcElem val
  | .checkVal sv ty =>
    match symInferTy copyIntoLoopArgTys sv with
    | some ty' =>
      if symTyCompat ty' ty then true
      else path == [true, true] && MirTy.beq ty tyU8 && isCopyIntoSrcElem sv
    | none => path == [true, true] && MirTy.beq ty tyU8 && isCopyIntoSrcElem sv
  | _ => false

set_option maxRecDepth 4096 in
private theorem copyInto_admitted :
    BodyStaticAdmittedV2 Captured.program Captured.body_2 = true := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem copyInto_entry_summary :
    symTreeSummaryAt copyIntoEntryObsChk
      (symExecTreeV2 Captured.body_2 copyIntoCuts 60 (initSymFrameV2 2 Captured.body_2) []) =
      some (true, copyIntoEntryTree) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem copyInto_step_summary_init :
    symTreeSummaryAt copyIntoStepObsChk
      (symExecFromCutStepV2 Captured.body_2 copyIntoCuts 80 (copyIntoCutFrame true (.arg 3) .entry) []) =
      some (true, copyIntoStepTree) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem copyInto_step_summary_iter :
    symTreeSummaryAt copyIntoStepObsChk
      (symExecFromCutStepV2 Captured.body_2 copyIntoCuts 80 (copyIntoCutFrame false (.arg 3) .entry) []) =
      some (true, copyIntoStepTree) := rfl

private theorem isCopyIntoSrcElem_eq {sv : SymValV2} (h : isCopyIntoSrcElem sv = true) :
    sv = copyIntoSrcElemSv := by
  cases sv with
  | load m ptr pt =>
    cases m <;> try (change false = true at h; cases h)
    cases ptr with
    | sliceDynElemPtr m2 et2 sl2 idx2 =>
      cases m2 <;> try (change false = true at h; cases h)
      cases et2 with
      | int w2 s2 =>
        cases w2 <;> try (change false = true at h; cases h)
        cases s2 <;> try (change false = true at h; cases h)
        cases sl2 with
        | arg j1 =>
          cases j1 with | zero => change false = true at h; cases h | succ j1 =>
          cases j1 with | zero => change false = true at h; cases h | succ j1 =>
          cases j1 with | succ _ => change false = true at h; cases h | zero =>
          cases idx2 with
          | arg j2 =>
            cases j2 with | zero => change false = true at h; cases h | succ j2 =>
            cases j2 with | zero => change false = true at h; cases h | succ j2 =>
            cases j2 with | zero => change false = true at h; cases h | succ j2 =>
            cases j2 with | succ _ => change false = true at h; cases h | zero =>
            cases pt with
            | int w s =>
              cases w <;> try (change false = true at h; cases h)
              cases s <;> try (change false = true at h; cases h)
              rfl
            | _ => change false = true at h; cases h
          | _ => change false = true at h; cases h
        | _ => change false = true at h; cases h
      | _ => change false = true at h; cases h
    | _ => change false = true at h; cases h
  | _ => change false = true at h; cases h

private theorem isCopyIntoDstIdx_eq {sv : SymValV2} (h : isCopyIntoDstIdx sv = true) :
    sv = copyIntoDstIdxSv := by
  cases sv with
  | binOp op l r =>
    cases op <;> try (change false = true at h; cases h)
    cases l with
    | arg j1 =>
      cases j1 with | zero => change false = true at h; cases h | succ j1 =>
      cases j1 with | succ _ => change false = true at h; cases h | zero =>
      cases r with
      | arg j2 =>
        cases j2 with | zero => change false = true at h; cases h | succ j2 =>
        cases j2 with | zero => change false = true at h; cases h | succ j2 =>
        cases j2 with | zero => change false = true at h; cases h | succ j2 =>
        cases j2 with | succ _ => change false = true at h; cases h | zero =>
        rfl
      | _ => change false = true at h; cases h
    | _ => change false = true at h; cases h
  | _ => change false = true at h; cases h

private theorem copyInto_verified (q : Query) (hValid : ValidEntryArgsV2 Captured.body_2 q) :
    ∃ (dstPtr srcPtr : PtrVal) (dstLen srcLen : UInt64) (off : ScalarVal)
      (dst0 src : List UInt8) (cm1 : CallerMemory),
      q.args = [.slicePtr dstPtr dstLen, .scalar off, .slicePtr srcPtr srcLen] ∧
      readByteSlice q.callerMem dstPtr dstLen.toNat = some dst0 ∧
      readByteSlice q.callerMem srcPtr srcLen.toNat = some src ∧
      WellFormedV2 (entryProgForBody Captured.program 2) q ∧
      returnsExact Captured.program 2 q ⟨.unit, cm1⟩ ∧
      readByteSlice cm1 dstPtr dstLen.toNat = some (specCopyInto dst0 off.bits.toNat src) ∧
      (∀ aid, dstPtr.allocId = some aid →
        untouchedOutside q.callerMem cm1 aid
          dstPtr.offsetBytes.toNat (dstPtr.offsetBytes.toNat + dstLen.toNat)) := by
  have hArgTys : (Captured.body_2.locals.drop 1).take Captured.body_2.argumentCount = copyIntoArgTys := rfl
  have hMatch : checkArgsMatchV2 q.args copyIntoArgTys = true := by rw [← hArgTys]; exact hValid.2.1
  have hRefs0 : refsValidInMemList (entryMemoryWithCaller q.callerMem) copyIntoArgTys q.args = true := by
    have hR := hValid.2.2.1; rw [hArgTys] at hR; exact hR
  have hSpans0 : spansPairwiseDisjoint (valueAccessSpansList (entryMemoryWithCaller q.callerMem) copyIntoArgTys q.args) = true := by
    have hS := hValid.2.2.2.1; rw [hArgTys] at hS; exact hS
  rcases q with ⟨args, cm⟩
  cases args with | nil => cases hMatch | cons a0 r1 =>
  have hP0 := (Bool.and_eq_true _ _).mp hMatch
  cases r1 with | nil => cases hP0.2 | cons a1 r2 =>
  have hP1 := (Bool.and_eq_true _ _).mp hP0.2
  cases r2 with | nil => cases hP1.2 | cons a2 r3 =>
  have hP2 := (Bool.and_eq_true _ _).mp hP1.2
  cases r3 with | cons _ _ => cases hP2.2 | nil =>
  let ⟨dstPtr, dstLen, hEqDst, hDstW⟩ := checkValV2_slice_u8_inv hP0.1
  let ⟨offBits, hEqOff, hOffLt64, _⟩ := checkValV2_uint_inv hP1.1
  let ⟨srcPtr, srcLen, hEqSrc, hSrcW⟩ := checkValV2_slice_u8_inv hP2.1
  subst hEqDst; subst hEqOff; subst hEqSrc
  have hR0 := (Bool.and_eq_true _ _).mp hRefs0
  have hR1 := (Bool.and_eq_true _ _).mp hR0.2
  have hR2 := (Bool.and_eq_true _ _).mp hR1.2
  let ⟨dst0, hDstInv0⟩ := byteSliceInv_of_refValid hValid.1 hR0.1
  let ⟨src, hSrcInv0⟩ := byteSliceInv_of_refValid hValid.1 hR2.1
  have hReadDst0 : readByteSlice cm dstPtr dstLen.toNat = some dst0 := readByteSlice_of_inv hDstInv0
  have hReadSrc0 : readByteSlice cm srcPtr srcLen.toNat = some src := readByteSlice_of_inv hSrcInv0
  have hDisj : ∀ wAid rAid, dstPtr.allocId = some wAid → srcPtr.allocId = some rAid →
      0 < dstLen.toNat → 0 < srcLen.toNat →
      rAid ≠ wAid ∨ dstPtr.offsetBytes.toNat + dstLen.toNat ≤ srcPtr.offsetBytes.toNat ∨
        srcPtr.offsetBytes.toNat + srcLen.toNat ≤ dstPtr.offsetBytes.toNat := by
    intro wAid rAid hWA hRA hDL hSL
    have hSp : spanDisjoint (true, wAid, dstPtr.offsetBytes.toNat, dstLen.toNat * 1)
        (false, rAid, srcPtr.offsetBytes.toNat, srcLen.toNat * 1) = true := by
      change spansPairwiseDisjoint (refAccessSpansList copyIntoArgTys
        [.slicePtr dstPtr dstLen, .scalar ⟨.isize, false, offBits⟩, .slicePtr srcPtr srcLen]) = true at hSpans0
      dsimp only [refAccessSpansList, refAccessSpans, copyIntoArgTys, tyU8, tyUsize, layoutOfTyV2] at hSpans0
      rw [hWA, hRA] at hSpans0
      dsimp only [List.append, spansPairwiseDisjoint, spanDisjointWith, Mutability.beq] at hSpans0
      exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hSpans0).1).1
    rw [Nat.mul_one, Nat.mul_one] at hSp
    rcases spanDisjoint_mut_shared_inv hSp hDL hSL with hNe | h1 | h2
    · left; exact fun h => hNe h.symm
    · right; left; exact h1
    · right; right; exact h2
  let off : Nat := offBits.toNat
  have hOffLt64' : off < Nat.pow 2 64 := hOffLt64
  have hOffBv : offBits = BitVec.ofNat 128 off := by
    apply bitVec_eq_of_toNat_eq
    rw [bv_toNat_ofNat_of_lt (Nat.lt_trans hOffLt64 (by decide))]
  have hDstLenLt64 : dstLen.toNat < Nat.pow 2 64 := Proof.Common.u64_toNat_lt dstLen
  have hSrcLenLt64 : srcLen.toNat < Nat.pow 2 64 := Proof.Common.u64_toNat_lt srcLen
  have hDstIsize : dstLen.toNat < isizeMaxBytes := hDstInv0.2.1
  have hSrcIsize : srcLen.toNat < isizeMaxBytes := hSrcInv0.2.1
  have hDstLenEq : dst0.length = dstLen.toNat := hDstInv0.1
  have hSrcLenEq : src.length = srcLen.toNat := hSrcInv0.1
  have hI63 : isizeMaxBytes = Nat.pow 2 63 := rfl
  have h63 : Nat.pow 2 63 < Nat.pow 2 64 := by decide
  let qArgs : List Val := [.slicePtr dstPtr dstLen, .scalar ⟨.isize, false, offBits⟩, .slicePtr srcPtr srcLen]
  let base0 := entryMemoryWithCaller cm
  let n0 : Nat := Nat.min srcLen.toNat (dstLen.toNat - off)
  have hN0LeSrc : n0 ≤ srcLen.toNat := nat_min_le_left _ _
  have hN0LeAvail : n0 ≤ dstLen.toNat - off := nat_min_le_right _ _
  have hN0Lt : ∀ x, x < n0 ↔ x < srcLen.toNat ∧ x < dstLen.toNat - off := fun x => nat_lt_min_iff x _ _
  let post : TerminalOut → Prop := fun o =>
    ∃ cm1 : CallerMemory,
      o = .returned ⟨.unit, cm1⟩ ∧
      readByteSlice cm1 dstPtr dstLen.toNat = some (specCopyInto dst0 off src) ∧
      (∀ aid, dstPtr.allocId = some aid →
        untouchedOutside cm cm1 aid
          dstPtr.offsetBytes.toNat (dstPtr.offsetBytes.toNat + dstLen.toNat))
  let mkLoopArgs (i : Nat) : List Val :=
    [.slicePtr dstPtr dstLen, .scalar ⟨.isize, false, offBits⟩, .slicePtr srcPtr srcLen, usizeVal i]
  have hArgEval : ∀ (args' : List Val) (m : MemoryState),
      Trusted.MirSemantics.getElem? args' 0 = some (.slicePtr dstPtr dstLen) →
      Trusted.MirSemantics.getElem? args' 1 = some (.scalar ⟨.isize, false, offBits⟩) →
      Trusted.MirSemantics.getElem? args' 2 = some (.slicePtr srcPtr srcLen) →
      (SymValV2.arg 0).evalFrom args' m = some (.slicePtr dstPtr dstLen) ∧
      (SymValV2.arg 1).evalFrom args' m = some (usizeVal off) ∧
      (SymValV2.arg 2).evalFrom args' m = some (.slicePtr srcPtr srcLen) ∧
      (SymValV2.sliceLen (.arg 0)).evalFrom args' m = some (usizeVal dstLen.toNat) ∧
      (SymValV2.sliceLen (.arg 2)).evalFrom args' m = some (usizeVal srcLen.toNat) := by
    intro args' m h0 h1 h2
    have ha0 : (SymValV2.arg 0).evalFrom args' m = some (.slicePtr dstPtr dstLen) := by
      rw [SymValV2.evalFrom_arg]; exact h0
    have ha1 : (SymValV2.arg 1).evalFrom args' m = some (usizeVal off) := by
      rw [SymValV2.evalFrom_arg, h1]
      change some (Val.scalar ⟨.isize, false, offBits⟩) = some (Val.scalar ⟨.isize, false, BitVec.ofNat 128 off⟩)
      rw [hOffBv]
    have ha2 : (SymValV2.arg 2).evalFrom args' m = some (.slicePtr srcPtr srcLen) := by
      rw [SymValV2.evalFrom_arg]; exact h2
    exact ⟨ha0, ha1, ha2, eval_sliceLen ha0, eval_sliceLen ha2⟩
  have hCutConc : ∀ (firstIter : Bool) (args1 : List Val) (m1 : MemoryState) (idxSv1 : SymValV2)
      (m2 : MemoryState) (i : Nat),
      off ≤ dstLen.toNat →
      Trusted.MirSemantics.getElem? args1 0 = some (.slicePtr dstPtr dstLen) →
      Trusted.MirSemantics.getElem? args1 1 = some (.scalar ⟨.isize, false, offBits⟩) →
      Trusted.MirSemantics.getElem? args1 2 = some (.slicePtr srcPtr srcLen) →
      idxSv1.evalFrom args1 m1 = some (usizeVal i) →
      ∃ ls,
        concretizeLocalsV2From args1 m1 (copyIntoCutFrame firstIter idxSv1 .entry).locals = some ls ∧
        concretizeLocalsV2From (mkLoopArgs i) m2 (copyIntoCutFrame firstIter (.arg 3) .entry).locals = some ls := by
    intro firstIter args1 m1 idxSv1 m2 i hLe h0 h1 h2 hIdx1
    let ⟨ha0, ha1, ha2, hl0, hl2⟩ := hArgEval args1 m1 h0 h1 h2
    let ⟨hb0, hb1, hb2, hlb0, hlb2⟩ := hArgEval (mkLoopArgs i) m2 rfl rfl rfl
    have hSub1 := eval_usize_sub hl0 ha1 hDstLenLt64 hLe
    have hSub2 := eval_usize_sub hlb0 hb1 hDstLenLt64 hLe
    have hIdx2 : (SymValV2.arg 3).evalFrom (mkLoopArgs i) m2 = some (usizeVal i) := by
      rw [SymValV2.evalFrom_arg]; rfl
    have hSame : Anneal.MirSymExec.V2.listMapOpt (SymSlotV2.concretizeFrom args1 m1) (copyIntoCutSlots firstIter idxSv1) =
        Anneal.MirSymExec.V2.listMapOpt (SymSlotV2.concretizeFrom (mkLoopArgs i) m2) (copyIntoCutSlots firstIter (.arg 3)) := by
      cases firstIter <;>
        (dsimp only [copyIntoCutSlots, Anneal.MirSymExec.V2.listMapOpt, List.foldr, SymSlotV2.concretizeFrom]
         try rw [ha0]; try rw [hb0]; try rw [ha1]; try rw [hb1]; try rw [ha2]; try rw [hb2]
         try rw [hSub1]; try rw [hSub2]; try rw [hIdx1]; try rw [hIdx2]
         try rw [hl2]; try rw [hlb2]; try rw [hl0]; try rw [hlb0]; rfl)
    have hEx : ∃ ls, Anneal.MirSymExec.V2.listMapOpt (SymSlotV2.concretizeFrom (mkLoopArgs i) m2)
        (copyIntoCutSlots firstIter (.arg 3)) = some ls := by
      cases firstIter
      · dsimp only [copyIntoCutSlots, Anneal.MirSymExec.V2.listMapOpt, List.foldr, SymSlotV2.concretizeFrom]
        rw [hb0, hb1, hb2, hSub2, hIdx2, hlb2, hlb0]
        dsimp only
        exact ⟨_, rfl⟩
      · dsimp only [copyIntoCutSlots, Anneal.MirSymExec.V2.listMapOpt, List.foldr, SymSlotV2.concretizeFrom]
        rw [hb0, hb1, hb2, hSub2, hIdx2]
        dsimp only
        exact ⟨_, rfl⟩
    let ⟨ls, hLs⟩ := hEx
    refine ⟨ls, ?_, ?_⟩
    · dsimp only [copyIntoCutFrame]; rw [concretizeLocalsV2From_binTreeOfList, hSame, hLs]
    · dsimp only [copyIntoCutFrame]; rw [concretizeLocalsV2From_binTreeOfList, hLs]
  -- Loop invariant `Inv rem s` and exit condition `Exit s`
  let Inv (rem : Nat) (s : State) : Prop :=
    off ≤ dstLen.toNat ∧
    ∃ (i : Nat) (firstIter : Bool) (curMem : MemoryState) (ls : List LocalSlot),
      i + rem = n0 ∧
      s = stateV2 (frameV2 2 4 0 ls) cm curMem ∧
      memInCallerScope cm curMem ∧
      curMem.allocations.map Allocation.allocId = cm.allocations.map Allocation.allocId ∧
      ByteSliceInv curMem true dstPtr dstLen (copyPrefix dst0 off src i) ∧
      ByteSliceInv curMem false srcPtr srcLen src ∧
      (∀ aid, dstPtr.allocId = some aid →
        untouchedOutside cm ⟨curMem.allocations⟩ aid
          (dstPtr.offsetBytes.toNat + off) (dstPtr.offsetBytes.toNat + off + i)) ∧
      concretizeLocalsV2From (mkLoopArgs i) curMem (copyIntoCutFrame firstIter (.arg 3) .entry).locals = some ls
  let Exit (s : State) : Prop := Inv 0 s
  let nextStop : Nat → State → Prop := fun k s' => match k with | 0 => False | r + 1 => Inv r s' ∨ Exit s'
  -- Step helper: runs one loop-head step from `Inv rem s`
  have hRunFromHead : ∀ rem s, Inv rem s →
      ∃ fStep, wpUntilOkV2 (entryProgForBody Captured.program 2) (nextStop rem) post fStep s := by
    intro rem s ⟨hLe, i, firstIter, curMem, ls, hSum, hS, hScope, hIds, hDstInv, hSrcInv, hUnt, hConcLs⟩
    subst hS
    have hILt64 : i < Nat.pow 2 64 := by omega
    let lArgs := mkLoopArgs i
    have hMatchL : checkArgsMatchV2 lArgs copyIntoLoopArgTys = true := by
      dsimp only [checkArgsMatchV2, lArgs, mkLoopArgs, copyIntoLoopArgTys]
      rw [hP0.1, hP1.1, hP2.1]
      have hCU : checkValV2 (usizeVal i) tyUsize = true := checkValV2_unsigned_of_lt (w := .isize) hILt64
      rw [hCU]; rfl
    let ⟨ha0, ha1, ha2, hl0, hl2⟩ := hArgEval lArgs curMem rfl rfl rfl
    have ha3 : (SymValV2.arg 3).evalFrom lArgs curMem = some (usizeVal i) := by
      rw [SymValV2.evalFrom_arg]; rfl
    have hSubEv : (SymValV2.binOp .sub (.sliceLen (.arg 0)) (.arg 1)).evalFrom lArgs curMem =
        some (usizeVal (dstLen.toNat - off)) := eval_usize_sub hl0 ha1 hDstLenLt64 hLe
    let Hstep : List Bool → Prop := fun path =>
      path = [true, true] → i < srcLen.toNat ∧ i < dstLen.toNat - off
    have hStepObs : ∀ path o, Hstep path → copyIntoStepObsChk path o = true →
        symObligationHoldsV2From lArgs curMem o := by
      intro path o hH hChk
      cases o with
      | reborrowValid m rm pt sv =>
        cases m <;> try (change false = true at hChk; cases hChk)
        cases rm with
        | shared =>
          cases pt with
          | slice et =>
            cases et with
            | int w s =>
              cases w <;> try (change false = true at hChk; cases hChk)
              cases s <;> try (change false = true at hChk; cases hChk)
              cases sv with
              | arg j =>
                cases j with | zero => change false = true at hChk; cases hChk | succ j =>
                cases j with | zero => change false = true at hChk; cases hChk | succ j =>
                cases j with | succ _ => change false = true at hChk; cases hChk | zero =>
                exact ⟨curMem, .slicePtr srcPtr srcLen, rfl, ha2, refValidInMem_shared_of_byteSliceInv hSrcInv⟩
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
                cases j with | succ _ => change false = true at hChk; cases hChk | zero =>
                exact ⟨curMem, .slicePtr dstPtr dstLen, rfl, ha0, refValidInMem_mut_of_byteSliceInv hDstInv⟩
              | _ => change false = true at hChk; cases hChk
            | _ => change false = true at hChk; cases hChk
          | _ => change false = true at hChk; cases hChk
      | sliceDynElemValid m et sl idx =>
        cases m <;> try (change false = true at hChk; cases hChk)
        cases et with
        | int w s =>
          cases w <;> try (change false = true at hChk; cases hChk)
          cases s <;> try (change false = true at hChk; cases hChk)
          cases sl with
          | arg j =>
            cases j with
            | zero =>
              change (path == [true, true] && isCopyIntoDstIdx idx) = true at hChk
              have hP := (Bool.and_eq_true _ _).mp hChk
              have hInB := hH (beq_iff_eq.mp hP.1)
              have hEqIdx := isCopyIntoDstIdx_eq hP.2
              subst hEqIdx
              have hIdxEv := eval_usize_add ha1 ha3 (by omega : off + i < Nat.pow 2 64)
              let ⟨aid, _, _, hAddr, hOffBlt, _, _, _⟩ := byteSliceInv_elemPtr_load hDstInv (by omega : off + i < dstLen.toNat)
              have hNatEq : (BitVec.ofNat 128 (off + i)).toNat = off + i :=
                bv_toNat_ofNat_of_lt (Nat.lt_trans (by omega : off + i < Nat.pow 2 64) (by decide))
              refine ⟨curMem, dstPtr, dstLen, ⟨.isize, false, BitVec.ofNat 128 (off + i)⟩, aid,
                dstPtr.offsetBytes.toNat + (off + i), rfl, ha0, hIdxEv, rfl, rfl, ?_, hOffBlt⟩
              rw [hNatEq]; exact hAddr
            | succ j =>
              cases j with | zero => change false = true at hChk; cases hChk | succ j =>
              cases j with | succ _ => change false = true at hChk; cases hChk | zero =>
              cases idx with
              | arg j2 =>
                cases j2 with | zero => change false = true at hChk; cases hChk | succ j2 =>
                cases j2 with | zero => change false = true at hChk; cases hChk | succ j2 =>
                cases j2 with | zero => change false = true at hChk; cases hChk | succ j2 =>
                cases j2 with | succ _ => change false = true at hChk; cases hChk | zero =>
                have hInB := hH (beq_iff_eq.mp hChk)
                let ⟨aid, _, _, hAddr, hOffBlt, _, _, _⟩ := byteSliceInv_elemPtr_load hSrcInv hInB.1
                have hNatEq : (BitVec.ofNat 128 i).toNat = i :=
                  bv_toNat_ofNat_of_lt (Nat.lt_trans hILt64 (by decide))
                refine ⟨curMem, srcPtr, srcLen, ⟨.isize, false, BitVec.ofNat 128 i⟩, aid,
                  srcPtr.offsetBytes.toNat + i, rfl, ha2, ha3, rfl, rfl, ?_, hOffBlt⟩
                rw [hNatEq]; exact hAddr
              | _ => change false = true at hChk; cases hChk
          | _ => change false = true at hChk; cases hChk
        | _ => change false = true at hChk; cases hChk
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
            | arg j1 =>
              cases j1 with | zero => change false = true at hChk; cases hChk | succ j1 =>
              cases j1 with | zero => change false = true at hChk; cases hChk | succ j1 =>
              cases j1 with | succ _ => change false = true at hChk; cases hChk | zero =>
              cases idx2 with
              | arg j2 =>
                cases j2 with | zero => change false = true at hChk; cases hChk | succ j2 =>
                cases j2 with | zero => change false = true at hChk; cases hChk | succ j2 =>
                cases j2 with | zero => change false = true at hChk; cases hChk | succ j2 =>
                cases j2 with | succ _ => change false = true at hChk; cases hChk | zero =>
                cases pt with
                | int w s =>
                  cases w <;> try (change false = true at hChk; cases hChk)
                  cases s <;> try (change false = true at hChk; cases hChk)
                  have hInB := hH (beq_iff_eq.mp hChk)
                  let ⟨aid, _, _, _, _, hDyn, hRead, _⟩ := byteSliceInv_elemPtr_load hSrcInv hInB.1
                  have hPtrEv : (SymValV2.sliceDynElemPtr .entry tyU8 (.arg 2) (.arg 3)).evalFrom lArgs curMem =
                      some (.ptr ⟨some aid, UInt64.ofNat (srcPtr.offsetBytes.toNat + i), .isize⟩) := by
                    rw [SymValV2.evalFrom_sliceDynElemPtr]; change (match some curMem with | none => none | some ms => match (SymValV2.arg 2).evalFrom lArgs curMem with | none => none | some sv => match (SymValV2.arg 3).evalFrom lArgs curMem with | none => none | some iv => valSliceDynElemPtr? ms tyU8 sv iv) = _; rw [ha2, ha3]; exact hDyn
                  exact ⟨curMem, _, byteVal (listGetD src i 0), rfl, hPtrEv, hRead⟩
                | _ => change false = true at hChk; cases hChk
              | _ => change false = true at hChk; cases hChk
            | _ => change false = true at hChk; cases hChk
          | _ => change false = true at hChk; cases hChk
        | _ => change false = true at hChk; cases hChk
      | writable m ptr' pt val =>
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
              cases j with | succ _ => change false = true at hChk; cases hChk | zero =>
              cases pt with
              | int w s =>
                cases w <;> try (change false = true at hChk; cases hChk)
                cases s <;> try (change false = true at hChk; cases hChk)
                change (path == [true, true] && isCopyIntoDstIdx idx2 && isCopyIntoSrcElem val) = true at hChk
                have h1 := (Bool.and_eq_true _ _).mp hChk
                have h2 := (Bool.and_eq_true _ _).mp h1.1
                have hInB := hH (beq_iff_eq.mp h2.1)
                have hEqI := isCopyIntoDstIdx_eq h2.2
                have hEqV := isCopyIntoSrcElem_eq h1.2
                subst hEqI; subst hEqV
                let ⟨sAid, _, _, _, _, hSrcDyn, _, hSrcLd⟩ := byteSliceInv_elemPtr_load hSrcInv hInB.1
                have hSrcPtrEv : (SymValV2.sliceDynElemPtr .entry tyU8 (.arg 2) (.arg 3)).evalFrom lArgs curMem =
                    some (.ptr ⟨some sAid, UInt64.ofNat (srcPtr.offsetBytes.toNat + i), .isize⟩) := by
                  rw [SymValV2.evalFrom_sliceDynElemPtr]; change (match some curMem with | none => none | some ms => match (SymValV2.arg 2).evalFrom lArgs curMem with | none => none | some sv => match (SymValV2.arg 3).evalFrom lArgs curMem with | none => none | some iv => valSliceDynElemPtr? ms tyU8 sv iv) = _; rw [ha2, ha3]; exact hSrcDyn
                have hSrcValEv : copyIntoSrcElemSv.evalFrom lArgs curMem = some (byteVal (listGetD src i 0)) := by
                  rw [SymValV2.evalFrom_load]; change (match some curMem with | none => none | some ms => match (SymValV2.sliceDynElemPtr .entry tyU8 (.arg 2) (.arg 3)).evalFrom lArgs curMem with | none => none | some pv => valLoadMem? ms tyU8 pv) = _; rw [hSrcPtrEv]; exact hSrcLd
                have hDstIdxEv := eval_usize_add ha1 ha3 (by omega : off + i < Nat.pow 2 64)
                let ⟨dAid, hDAid, _, _, _, hDstDyn, _, _⟩ := byteSliceInv_elemPtr_load hDstInv (by omega : off + i < dstLen.toNat)
                let ⟨mNext, dAid', hDAid', hWrPtr, _, _, _, _, _⟩ := byteSliceInv_store (listGetD src i 0) hDstInv (by omega : off + i < dstLen.toNat)
                rw [hDAid] at hDAid'; cases hDAid'
                have hDstPtrEv : (SymValV2.sliceDynElemPtr .entry tyU8 (.arg 0) copyIntoDstIdxSv).evalFrom lArgs curMem =
                    some (.ptr ⟨some dAid, UInt64.ofNat (dstPtr.offsetBytes.toNat + (off + i)), .isize⟩) := by
                  rw [SymValV2.evalFrom_sliceDynElemPtr]; change (match some curMem with | none => none | some ms => match (SymValV2.arg 0).evalFrom lArgs curMem with | none => none | some sv => match copyIntoDstIdxSv.evalFrom lArgs curMem with | none => none | some iv => valSliceDynElemPtr? ms tyU8 sv iv) = _; rw [ha0, hDstIdxEv]; exact hDstDyn
                exact ⟨curMem, _, byteVal (listGetD src i 0), mNext, rfl, hDstPtrEv, hSrcValEv, checkValV2_byteVal _, hWrPtr⟩
              | _ => change false = true at hChk; cases hChk
            | _ => change false = true at hChk; cases hChk
          | _ => change false = true at hChk; cases hChk
        | _ => change false = true at hChk; cases hChk
      | checkVal sv ty =>
        have hExtra : (path == [true, true] && MirTy.beq ty tyU8 && isCopyIntoSrcElem sv) = true →
            symObligationHoldsV2From lArgs curMem (.checkVal sv ty) := by
          intro hEx
          have h1 := (Bool.and_eq_true _ _).mp hEx
          have h2 := (Bool.and_eq_true _ _).mp h1.1
          have hInB := hH (beq_iff_eq.mp h2.1)
          have hTyEq := MirTy.beq_iff.mp h2.2
          have hSvEq := isCopyIntoSrcElem_eq h1.2
          subst hTyEq; subst hSvEq
          let ⟨sAid, _, _, _, _, hSrcDyn, _, hSrcLd⟩ := byteSliceInv_elemPtr_load hSrcInv hInB.1
          have hSrcPtrEv : (SymValV2.sliceDynElemPtr .entry tyU8 (.arg 2) (.arg 3)).evalFrom lArgs curMem =
              some (.ptr ⟨some sAid, UInt64.ofNat (srcPtr.offsetBytes.toNat + i), .isize⟩) := by
            rw [SymValV2.evalFrom_sliceDynElemPtr]; change (match some curMem with | none => none | some ms => match (SymValV2.arg 2).evalFrom lArgs curMem with | none => none | some sv => match (SymValV2.arg 3).evalFrom lArgs curMem with | none => none | some iv => valSliceDynElemPtr? ms tyU8 sv iv) = _; rw [ha2, ha3]; exact hSrcDyn
          have hSrcValEv : copyIntoSrcElemSv.evalFrom lArgs curMem = some (byteVal (listGetD src i 0)) := by
            rw [SymValV2.evalFrom_load]; change (match some curMem with | none => none | some ms => match (SymValV2.sliceDynElemPtr .entry tyU8 (.arg 2) (.arg 3)).evalFrom lArgs curMem with | none => none | some pv => valLoadMem? ms tyU8 pv) = _; rw [hSrcPtrEv]; exact hSrcLd
          exact ⟨byteVal (listGetD src i 0), hSrcValEv, checkValV2_byteVal _⟩
        dsimp only [copyIntoStepObsChk] at hChk
        cases hInf : symInferTy copyIntoLoopArgTys sv with
        | some ty' =>
          rw [hInf] at hChk
          change (if symTyCompat ty' ty then true else (path == [true, true] && MirTy.beq ty tyU8 && isCopyIntoSrcElem sv)) = true at hChk
          cases hComp : symTyCompat ty' ty with
          | true =>
            let ⟨v, hEv, hC⟩ := symInferTy_sound (base := curMem) hMatchL hInf
            exact ⟨v, hEv, checkValV2_of_symTyCompat hC hComp⟩
          | false =>
            rw [ite_bool_false hComp] at hChk
            exact hExtra hChk
        | none =>
          rw [hInf] at hChk
          exact hExtra hChk
      | _ => change false = true at hChk; cases hChk
    let onCB : BasicBlockId → FrameState → MemoryState → Prop := fun _ fr m' => nextStop rem (stateV2 fr cm m')
    have hRetPath : ∀ path, Hstep path → ¬ (i < srcLen.toNat ∧ i < dstLen.toNat - off) →
        SymTreeHoldsPath (entryProgForBody Captured.program 2) ⟨lArgs, cm⟩ curMem post
          onCB (fun _ _ _ _ _ _ => False) Hstep (.ret .unit (.conc .unit) [] .entry) path := by
      intro path hHp hNotIn
      have hNotLtN0 : ¬ i < n0 := fun h => hNotIn ((hN0Lt i).mp h)
      have hIEqN0 : i = n0 := by omega
      have hExt : extractCallerMemory cm curMem = ⟨curMem.allocations⟩ :=
        extractCallerMemory_of_same_allocIds hValid.1 hIds
      refine ⟨hHp, curMem, .unit, rfl, rfl, rfl, rfl, ⟨curMem.allocations⟩, ?_, ?_, ?_⟩
      · rw [hExt]
      · have hSpecEq : copyPrefix dst0 off src i = specCopyInto dst0 off src := by
          rw [hIEqN0]; dsimp only [n0]; rw [← hSrcLenEq, ← hDstLenEq]
          exact copyPrefix_eq_specCopyInto dst0 off src (by rw [hDstLenEq]; exact hLe)
        rw [← hSpecEq]
        exact readByteSlice_of_inv (cm := ⟨curMem.allocations⟩) hDstInv
      · intro aid hAid
        exact untouchedOutside_widen (by omega) (by omega) (hUnt aid hAid)
    have hStripped : SymTreeHoldsPath (entryProgForBody Captured.program 2) ⟨lArgs, cm⟩ curMem post
        onCB (fun _ _ _ _ _ _ => False) Hstep copyIntoStepTree [] := by
      refine ⟨(fun h => by cases h), decide (i < srcLen.toNat),
        eval_usize_lt ha3 hl2 hILt64 hSrcLenLt64, ?_, ?_⟩
      · intro hF
        exact hRetPath [false] (fun h => by cases h) (fun h => by have := of_decide_eq_false hF; exact this h.1)
      · intro hT
        have hLtSrc : i < srcLen.toNat := of_decide_eq_true hT
        refine ⟨(fun h => by cases h), decide (i < dstLen.toNat - off),
          eval_usize_lt ha3 hSubEv hILt64 (by omega), ?_, ?_⟩
        · intro hF2
          exact hRetPath [true, false] (fun h => by cases h)
            (fun h => by have := of_decide_eq_false hF2; exact this h.2)
        · intro hT2
          have hLtAvail : i < dstLen.toNat - off := of_decide_eq_true hT2
          have hInB : i < srcLen.toNat ∧ i < dstLen.toNat - off := ⟨hLtSrc, hLtAvail⟩
          have hHtt : Hstep [true, true] := fun _ => hInB
          have hILtN0 : i < n0 := (hN0Lt i).mpr hInB
          have hRemPos : ∃ r, rem = r + 1 := by
            cases rem with
            | zero => omega
            | succ r => exact ⟨r, rfl⟩
          let ⟨r, hRemEq⟩ := hRemPos
          have hAssert1 : (SymValV2.binOp .lt (.arg 3) (.sliceLen (.arg 2))).evalFrom lArgs curMem = some (.bool true) := by
            rw [eval_usize_lt ha3 hl2 hILt64 hSrcLenLt64, decide_eq_true hLtSrc]
          have hDstIdxEv := eval_usize_add ha1 ha3 (by omega : off + i < Nat.pow 2 64)
          have hAssert2 : (SymValV2.binOp .lt copyIntoDstIdxSv (.sliceLen (.arg 0))).evalFrom lArgs curMem = some (.bool true) := by
            rw [eval_usize_lt hDstIdxEv hl0 (by omega) hDstLenLt64, decide_eq_true (by omega)]
          refine ⟨hHtt, hAssert1, hHtt, hAssert2, hHtt, ?_⟩
          let ⟨sAid, _, _, _, _, hSrcDyn, _, hSrcLd⟩ := byteSliceInv_elemPtr_load hSrcInv hLtSrc
          have hSrcPtrEv : (SymValV2.sliceDynElemPtr .entry tyU8 (.arg 2) (.arg 3)).evalFrom lArgs curMem =
              some (.ptr ⟨some sAid, UInt64.ofNat (srcPtr.offsetBytes.toNat + i), .isize⟩) := by
            rw [SymValV2.evalFrom_sliceDynElemPtr]; change (match some curMem with | none => none | some ms => match (SymValV2.arg 2).evalFrom lArgs curMem with | none => none | some sv => match (SymValV2.arg 3).evalFrom lArgs curMem with | none => none | some iv => valSliceDynElemPtr? ms tyU8 sv iv) = _; rw [ha2, ha3]; exact hSrcDyn
          have hSrcValEv : copyIntoSrcElemSv.evalFrom lArgs curMem = some (byteVal (listGetD src i 0)) := by
            rw [SymValV2.evalFrom_load]; change (match some curMem with | none => none | some ms => match (SymValV2.sliceDynElemPtr .entry tyU8 (.arg 2) (.arg 3)).evalFrom lArgs curMem with | none => none | some pv => valLoadMem? ms tyU8 pv) = _; rw [hSrcPtrEv]; exact hSrcLd
          let ⟨dAid, hDAid, _, _, _, hDstDyn, _, _⟩ := byteSliceInv_elemPtr_load hDstInv (by omega : off + i < dstLen.toNat)
          let ⟨mNext, dAid', hDAid', hWrPtr, hStore, hIdsStep, hDstInv1, hUStep, _⟩ :=
            byteSliceInv_store (listGetD src i 0) hDstInv (by omega : off + i < dstLen.toNat)
          rw [hDAid] at hDAid'; cases hDAid'
          have hDstPtrEv : (SymValV2.sliceDynElemPtr .entry tyU8 (.arg 0) copyIntoDstIdxSv).evalFrom lArgs curMem =
              some (.ptr ⟨some dAid, UInt64.ofNat (dstPtr.offsetBytes.toNat + (off + i)), .isize⟩) := by
            rw [SymValV2.evalFrom_sliceDynElemPtr]; change (match some curMem with | none => none | some ms => match (SymValV2.arg 0).evalFrom lArgs curMem with | none => none | some sv => match copyIntoDstIdxSv.evalFrom lArgs curMem with | none => none | some iv => valSliceDynElemPtr? ms tyU8 sv iv) = _; rw [ha0, hDstIdxEv]; exact hDstDyn
          have hMemNextEv : copyIntoStepMem.evalFrom lArgs curMem = some mNext := by
            rw [SymMemV2.evalFrom_store]; change (match some curMem with | none => none | some ms => match (SymValV2.sliceDynElemPtr .entry tyU8 (.arg 0) copyIntoDstIdxSv).evalFrom lArgs curMem with | none => none | some pv => match copyIntoSrcElemSv.evalFrom lArgs curMem with | none => none | some vv => valStoreMem? ms tyU8 pv vv) = _; rw [hDstPtrEv, hSrcValEv]; exact hStore
          have hNextI : (SymValV2.binOp .add (.arg 3) (.conc (usizeVal 1))).evalFrom lArgs curMem = some (usizeVal (i + 1)) :=
            eval_usize_add ha3 (SymValV2.evalFrom_conc lArgs curMem (usizeVal 1)) (by omega)
          let ⟨lsNext, hConcBack, hConcNext⟩ := hCutConc false lArgs curMem
            (.binOp .add (.arg 3) (.conc (usizeVal 1))) mNext (i + 1) hLe rfl rfl rfl hNextI
          have hSrcInv1 : ByteSliceInv mNext false srcPtr srcLen src := by
            let ⟨aW, hAWFind, _⟩ := hDstInv.2.2.2 dAid hDAid
            exact byteSliceInv_of_untouched_shared hSrcInv hUStep ⟨aW, hAWFind⟩ (fun rAid hRA hSL =>
              match hDisj dAid rAid hDAid hRA (by omega) hSL with
              | Or.inl hNe => Or.inl hNe
              | Or.inr (Or.inl h1) => Or.inr (Or.inl (by omega))
              | Or.inr (Or.inr h2) => Or.inr (Or.inr (by omega)))
          have hScopeNext : memInCallerScope cm mNext := memInCallerScope_writeMemPtrV2 hScope hWrPtr
          have hUntNext : ∀ aid, dstPtr.allocId = some aid →
              untouchedOutside cm ⟨mNext.allocations⟩ aid
                (dstPtr.offsetBytes.toNat + off) (dstPtr.offsetBytes.toNat + off + (i + 1)) := by
            intro aid hAid
            rw [hDAid] at hAid; cases hAid
            exact untouchedOutside_trans
              (untouchedOutside_widen (Nat.le_refl _) (by omega) (hUnt dAid hDAid))
              (untouchedOutside_widen (by omega) (by omega) hUStep)
          refine ⟨mNext, frameV2 2 4 0 lsNext, hMemNextEv, ?_, ?_⟩
          · dsimp only [SymFrameV2.concretizeFrom, copyIntoCutFrame] at hConcBack ⊢
            rw [hConcBack]
          · dsimp only [onCB]; rw [hRemEq]; left
            exact ⟨hLe, i + 1, false, mNext, lsNext, by omega, rfl, hScopeNext,
              hIdsStep.trans hIds, hDstInv1, hSrcInv1, hUntNext, hConcNext⟩
    have hSumm : symTreeSummaryAt copyIntoStepObsChk
        (symExecFromCutStepV2 Captured.body_2 copyIntoCuts 80 (copyIntoCutFrame firstIter (.arg 3) .entry) []) =
        some (true, copyIntoStepTree) := by
      cases firstIter with
      | true => exact copyInto_step_summary_init
      | false => exact copyInto_step_summary_iter
    let ⟨t, hExec, hHolds⟩ := symTreeSummaryAt_sound hSumm hStepObs hStripped
    exact symExecFromCutStepV2_wpUntilOkV2_from
      (p := entryProgForBody Captured.program 2) (body := Captured.body_2)
      (q := ⟨lArgs, cm⟩) (base := curMem) (cuts := copyIntoCuts)
      (stop := nextStop rem)
      (post := post) (onCutBlock := onCB) (onCutCall := fun _ _ _ _ _ _ => False)
      hValid.1 hScope
      (fun _ fr m' h => ⟨0, wpUntilV2_stop h⟩)
      (fun _ _ _ _ _ _ h => False.elim h)
      rfl rfl (binTreeOfList_wf _) hConcLs hExec hHolds
  -- Entry symbolic execution
  have hEntryObs : ∀ path o, True → copyIntoEntryObsChk path o = true → symObligationHoldsV2From qArgs base0 o := by
    intro path o _ hChk
    let ⟨ha0, _, _, _, _⟩ := hArgEval qArgs base0 rfl rfl rfl
    cases o with
    | reborrowValid m rm pt sv =>
      cases m <;> try (change false = true at hChk; cases hChk)
      cases rm <;> try (change false = true at hChk; cases hChk)
      cases pt with
      | slice et =>
        cases et with
        | int w s =>
          cases w <;> try (change false = true at hChk; cases hChk)
          cases s <;> try (change false = true at hChk; cases hChk)
          cases sv with
          | arg j =>
            cases j with | succ _ => change false = true at hChk; cases hChk | zero =>
            exact ⟨base0, .slicePtr dstPtr dstLen, rfl, ha0, refValidInMem_shared_of_byteSliceInv hDstInv0⟩
          | _ => change false = true at hChk; cases hChk
        | _ => change false = true at hChk; cases hChk
      | _ => change false = true at hChk; cases hChk
    | checkVal sv ty =>
      dsimp only [copyIntoEntryObsChk] at hChk
      cases hInf : symInferTy copyIntoArgTys sv with
      | none => rw [hInf] at hChk; cases hChk
      | some ty' =>
        rw [hInf] at hChk
        let ⟨v, hEv, hC⟩ := symInferTy_sound (base := base0) hMatch hInf
        exact ⟨v, hEv, checkValV2_of_symTyCompat hC hChk⟩
    | _ => change false = true at hChk; cases hChk
  let onEntryCB : BasicBlockId → FrameState → MemoryState → Prop := fun _ fr m' => Inv n0 (stateV2 fr cm m')
  have hEntryStripped : SymTreeHoldsPath (entryProgForBody Captured.program 2) ⟨qArgs, cm⟩ base0 post
      onEntryCB (fun _ _ _ _ _ _ => False) (fun _ => True) copyIntoEntryTree [] := by
    let ⟨ha0, ha1, _, hl0, _⟩ := hArgEval qArgs base0 rfl rfl rfl
    refine ⟨trivial, decide (off ≤ dstLen.toNat), eval_usize_le ha1 hl0 hOffLt64' hDstLenLt64, ?_, ?_⟩
    · intro hF
      have hNotLe : ¬ off ≤ dst0.length := by rw [hDstLenEq]; exact of_decide_eq_false hF
      have hSpecNo : specCopyInto dst0 off src = dst0 := by
        unfold specCopyInto; rw [Proof.Common.ite_prop_false hNotLe]
      refine ⟨trivial, base0, .unit, rfl, rfl, rfl, rfl, cm, ?_, ?_, ?_⟩
      · rw [extractCallerMemory_entry cm hValid.1]
      · rw [hSpecNo]; exact hReadDst0
      · intro aid _; exact untouchedOutside_refl cm aid _ _
    · intro hT
      have hLe : off ≤ dstLen.toNat := of_decide_eq_true hT
      let ⟨ls0, hConc0, hConcHead0⟩ := hCutConc true qArgs base0 (.conc (usizeVal 0)) base0 0 hLe rfl rfl rfl rfl
      refine ⟨trivial, base0, frameV2 2 4 0 ls0, rfl, ?_, ?_⟩
      · dsimp only [SymFrameV2.concretizeFrom, copyIntoCutFrame] at hConc0 ⊢
        rw [hConc0]
      · exact ⟨hLe, 0, true, base0, ls0, Nat.zero_add n0, rfl, memInCallerScope_entry cm, rfl,
          hDstInv0, hSrcInv0, fun aid _ => untouchedOutside_refl cm aid _ _, hConcHead0⟩
  let ⟨tEntry, hExecEntry, hHoldsEntry⟩ := symTreeSummaryAt_sound copyInto_entry_summary hEntryObs hEntryStripped
  let ⟨out, ⟨cm1, hOutEq, hRead1, hUnt1⟩, hWf, hNdiv, hBeh, hSat⟩ :=
    exact_of_symCutLoop_countdown
      (p := Captured.program) (defId := 2) (body := Captured.body_2) (q := ⟨qArgs, cm⟩)
      (cuts := copyIntoCuts) (entryFuel := 60) (n0 := n0) (Inv := Inv) (Exit := Exit) (post := post)
      rfl copyInto_admitted hValid rfl
      (fun k hk => by
        dsimp only [Captured.body_2] at hk
        cases k with | zero => exact ⟨_, rfl⟩ | succ k =>
        cases k with | zero => exact ⟨_, rfl⟩ | succ k =>
        cases k with | zero => exact ⟨_, rfl⟩ | succ _ => omega)
      hExecEntry (fun _ _ _ h => Or.inl h) hHoldsEntry
      (fun _ h => h)
      (fun r s hInv => hRunFromHead (r + 1) s hInv)
      (fun s hEx => wpUntilV2_to_runsV2 (hRunFromHead 0 s hEx) (fun _ h => False.elim h))
  subst hOutEq
  exact ⟨dstPtr, srcPtr, dstLen, srcLen, ⟨.isize, false, offBits⟩, dst0, src, cm1,
    rfl, hReadDst0, hReadSrc0, hWf, ⟨hNdiv, hBeh, hSat⟩, hRead1, hUnt1⟩

/-! ## Body 1: `keccak::squeeze_block_at` -/

private def squeezePrefix (st : List UInt64) (out : List UInt8) (off : Nat) : Nat → List UInt8
  | 0 => out
  | k + 1 =>
    Spec.Model.listSet (squeezePrefix st out off k) (off + k)
      (specWordByte (listGetD st (k / 8) 0) (k % 8))

private theorem squeezePrefix_len (st : List UInt64) (out : List UInt8) (off : Nat) :
    ∀ k, (squeezePrefix st out off k).length = out.length
  | 0 => rfl
  | k + 1 => (listSet_length_m _ _ _).trans (squeezePrefix_len st out off k)

private theorem squeezePrefix_getD (st : List UInt64) (out : List UInt8) (off : Nat) :
    ∀ k idx, idx < out.length →
      listGetD (squeezePrefix st out off k) idx 0 =
        if off ≤ idx ∧ idx < off + k then
          specWordByte (listGetD st ((idx - off) / 8) 0) ((idx - off) % 8)
        else listGetD out idx 0
  | 0, idx, _ => by rw [Nat.add_zero, Proof.Common.ite_prop_false (by omega)]; rfl
  | k + 1, idx, hIdx => by
    dsimp only [squeezePrefix]
    cases hEq : decide (idx = off + k) with
    | true =>
      have hI : idx = off + k := of_decide_eq_true hEq
      subst hI
      rw [listGetD_listSet_eq 0 _ (off + k) _ (by rw [squeezePrefix_len]; exact hIdx),
          Proof.Common.ite_prop_true (by omega)]
      have hSub : off + k - off = k := by omega
      rw [hSub]
    | false =>
      have hNe : idx ≠ off + k := of_decide_eq_false hEq
      rw [listGetD_listSet_ne 0 _ (off + k) idx _ hNe, squeezePrefix_getD st out off k idx hIdx]
      cases hIn : decide (off ≤ idx ∧ idx < off + k) with
      | true =>
        have hP := of_decide_eq_true hIn
        rw [Proof.Common.ite_prop_true hP, Proof.Common.ite_prop_true (by omega)]
      | false =>
        have hP := of_decide_eq_false hIn
        rw [Proof.Common.ite_prop_false hP, Proof.Common.ite_prop_false (by omega)]

private theorem squeezePrefix_eq_specSqueezeBlockAt (st : List UInt64) (out : List UInt8) (off : Nat)
    (hLt : off < out.length) :
    squeezePrefix st out off (Nat.min 136 (Nat.min (out.length - off) (8 * st.length))) =
      specSqueezeBlockAt st out off := by
  unfold specSqueezeBlockAt
  rw [Proof.Common.ite_prop_true hLt]
  let n0 := Nat.min 136 (Nat.min (out.length - off) (8 * st.length))
  have hN1 : n0 ≤ 136 := nat_min_le_left _ _
  have hN2 : n0 ≤ out.length - off := Nat.le_trans (nat_min_le_right _ _) (nat_min_le_left _ _)
  have hN3 : n0 ≤ 8 * st.length := Nat.le_trans (nat_min_le_right _ _) (nat_min_le_right _ _)
  have hNLt : ∀ x, x < n0 ↔ x < 136 ∧ x < out.length - off ∧ x < 8 * st.length := fun x => by
    dsimp only [n0]; rw [nat_lt_min_iff, nat_lt_min_iff]
  let f : Nat → UInt8 := fun idx =>
    if (decide (off ≤ idx) && decide (idx - off < RATE) && decide ((idx - off) / 8 < st.length)) = true then
      specWordByte (listGetD st ((idx - off) / 8) 0) ((idx - off) % 8)
    else listGetD out idx 0
  change squeezePrefix st out off n0 = (List.range out.length).map f
  apply list_eq_of_len_getD 0 _ _ (by rw [squeezePrefix_len, list_map_range_len])
  intro idx hIdx
  rw [squeezePrefix_len] at hIdx
  rw [squeezePrefix_getD st out off n0 idx hIdx, listGetD_map_range 0 f out.length idx hIdx]
  dsimp only [f]
  cases h1 : decide (off ≤ idx) with
  | false =>
    have h1' := of_decide_eq_false h1
    rw [Proof.Common.ite_prop_false (fun hp => h1' hp.1)]; rfl
  | true =>
    have h1' := of_decide_eq_true h1
    cases h2 : decide (idx - off < RATE) with
    | false =>
      have h2' : ¬ idx - off < 136 := of_decide_eq_false h2
      have hOut : ¬ (off ≤ idx ∧ idx < off + n0) := by omega
      rw [Proof.Common.ite_prop_false hOut]; rfl
    | true =>
      have h2' : idx - off < 136 := of_decide_eq_true h2
      cases h3 : decide ((idx - off) / 8 < st.length) with
      | true =>
        have h3' := of_decide_eq_true h3
        have hSubLt : idx - off < n0 := (hNLt (idx - off)).mpr ⟨h2', by omega, by omega⟩
        have hIn : off ≤ idx ∧ idx < off + n0 := by omega
        rw [Proof.Common.ite_prop_true hIn]; rfl
      | false =>
        have h3' := of_decide_eq_false h3
        have hOut : ¬ (off ≤ idx ∧ idx < off + n0) := by omega
        rw [Proof.Common.ite_prop_false hOut]; rfl

private abbrev squeezeArgTys : List MirTy :=
  [.ref .shared (.slice tyU64), .ref .mut (.slice tyU8), tyUsize]

private abbrev squeezeLoopArgTys : List MirTy :=
  [.ref .shared (.slice tyU64), .ref .mut (.slice tyU8), tyUsize, tyUsize]

private abbrev squeezeCuts : SymCutConfigV2 := ⟨[4], [], []⟩

private abbrev squeezeCutSlots (firstIter : Bool) (idxSv : SymValV2) : List SymSlotV2 :=
  [ .uninit .unit,                                                      -- 0
    .val (.arg 0),                                                      -- 1: state
    .val (.arg 1),                                                      -- 2: out
    .val (.arg 2),                                                      -- 3: offset
    .uninit .bool,                                                      -- 4
    .dead, .dead, .dead,                                                -- 5, 6, 7
    .val (.binOp .sub (.sliceLen (.arg 1)) (.arg 2)),                   -- 8: avail
    .dead, .dead, .dead,                                                -- 9, 10, 11
    .val idxSv,                                                         -- 12: i
    match firstIter with | true => .uninit .unit | false => .val (.conc .unit), -- 13
    .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,             -- 14..21
    .uninit .bool,                                                      -- 22
    .dead, .dead, .dead, .dead, .dead,                                  -- 23..27
    .uninit .bool,                                                      -- 28
    match firstIter with | true => .uninit tyUsize | false => .val (.sliceLen (.arg 0)), -- 29
    .uninit .bool,                                                      -- 30
    .dead, .dead, .dead,                                                -- 31, 32, 33
    .uninit .bool,                                                      -- 34
    .dead, .dead, .dead, .dead, .dead, .dead, .dead,                    -- 35..41
    .uninit (.rawPtr .shared (.slice tyU8)),                            -- 42
    match firstIter with | true => .uninit tyUsize | false => .val (.sliceLen (.arg 1)), -- 43
    .uninit .bool,                                                      -- 44
    .uninit .never,                                                     -- 45
    .dead,                                                              -- 46
    .uninit .never ]                                                    -- 47

private noncomputable def squeezeCutFrame (firstIter : Bool) (idxSv : SymValV2) (mem : SymMemV2) : SymFrameV2 :=
  ⟨1, 4, 0, binTreeOfList (squeezeCutSlots firstIter idxSv), mem⟩

private abbrev squeezeDiv8Sv : SymValV2 := .binOp .div (.arg 3) (.conc (usizeVal 8))
private abbrev squeezeRem8Sv : SymValV2 := .binOp .rem (.arg 3) (.conc (usizeVal 8))
private abbrev squeezeShiftSv : SymValV2 := .binOp .mul (.conc (usizeVal 8)) squeezeRem8Sv
private abbrev squeezeLaneSv : SymValV2 := .load .entry (.sliceDynElemPtr .entry tyU64 (.arg 0) squeezeDiv8Sv) tyU64
private abbrev squeezeShrSv : SymValV2 := .binOp .shr squeezeLaneSv squeezeShiftSv
private abbrev squeezeByteSv : SymValV2 := .intCast tyU8 squeezeShrSv
private abbrev squeezeOutIdxSv : SymValV2 := .binOp .add (.arg 2) (.arg 3)
private abbrev squeezeEq8ZeroSv : SymValV2 := .binOp .eq (.conc (usizeVal 8)) (.conc (usizeVal 0))

private abbrev squeezeStepMem : SymMemV2 :=
  .store .entry (.sliceDynElemPtr .entry tyU8 (.arg 1) squeezeOutIdxSv) tyU8 squeezeByteSv

private noncomputable def squeezeEntryTree : SymTreeV2 :=
  .splitBool (.binOp .lt (.arg 2) (.sliceLen (.arg 1))) []
    (.ret .unit (.conc .unit) [] .entry)
    (.cutBlock 4 (squeezeCutFrame true (.conc (usizeVal 0)) .entry) [])

private noncomputable def squeezeStepTree : SymTreeV2 :=
  .splitBool (.binOp .lt (.arg 3) (.conc (usizeVal 136))) []
    (.ret .unit (.conc .unit) [] .entry)
    (.splitBool (.binOp .lt (.arg 3) (.binOp .sub (.sliceLen (.arg 1)) (.arg 2))) []
      (.ret .unit (.conc .unit) [] .entry)
      (.assertGuard squeezeEq8ZeroSv false []
        (.splitBool (.binOp .lt squeezeDiv8Sv (.sliceLen (.arg 0))) []
          (.ret .unit (.conc .unit) [] .entry)
          (.assertGuard squeezeEq8ZeroSv false []
            (.assertGuard (.binOp .lt squeezeDiv8Sv (.sliceLen (.arg 0))) true []
              (.assertGuard squeezeEq8ZeroSv false []
                (.assertGuard (.binOp .lt squeezeOutIdxSv (.sliceLen (.arg 1))) true []
                  (.cutBlock 4 (squeezeCutFrame false (.binOp .add (.arg 3) (.conc (usizeVal 1))) squeezeStepMem) []))))))))

private noncomputable def squeezeEntryObsChk (_path : List Bool) : SymObligationV2 → Bool
  | .reborrowValid .entry .shared (.slice (.int .i8 false)) (.arg 1) => true
  | .checkVal sv ty =>
    match symInferTy squeezeArgTys sv with
    | some ty' => symTyCompat ty' ty
    | none => false
  | _ => false

private def isConstUsize8 : SymValV2 → Bool
  | .conc (.scalar ⟨.isize, false, bits⟩) => Nat.beq bits.toNat 8
  | _ => false

private def isSqueezeDiv8 : SymValV2 → Bool
  | .binOp .div (.arg 3) c => isConstUsize8 c
  | _ => false

private def isSqueezeRem8 : SymValV2 → Bool
  | .binOp .rem (.arg 3) c => isConstUsize8 c
  | _ => false

private def isSqueezeShift : SymValV2 → Bool
  | .binOp .mul c r => isConstUsize8 c && isSqueezeRem8 r
  | _ => false

private def isSqueezeLane : SymValV2 → Bool
  | .load .entry (.sliceDynElemPtr .entry (.int .i64 false) (.arg 0) idx) (.int .i64 false) => isSqueezeDiv8 idx
  | _ => false

private def isSqueezeShr : SymValV2 → Bool
  | .binOp .shr l s => isSqueezeLane l && isSqueezeShift s
  | _ => false

private def isSqueezeByte : SymValV2 → Bool
  | .intCast (.int .i8 false) x => isSqueezeShr x
  | _ => false

private def isSqueezeOutIdx : SymValV2 → Bool
  | .binOp .add (.arg 2) (.arg 3) => true
  | _ => false

private def isSqueezeDivLtLen : SymValV2 → Bool
  | .binOp .lt l (.sliceLen (.arg 0)) => isSqueezeDiv8 l
  | _ => false

private def squeezeCheckValExtra (path : List Bool) (sv : SymValV2) (ty : MirTy) : Bool :=
  if path == [true, true] || path == [true, true, true] then
    match ty with
    | .int .isize false => isSqueezeDiv8 sv || isSqueezeRem8 sv || isSqueezeShift sv
    | .bool => isSqueezeDivLtLen sv
    | .int .i64 false => path == [true, true, true] && (isSqueezeLane sv || isSqueezeShr sv)
    | .int .i8 false => path == [true, true, true] && isSqueezeByte sv
    | _ => false
  else false

private noncomputable def squeezeStepObsChk (path : List Bool) : SymObligationV2 → Bool
  | .reborrowValid .entry .shared (.slice (.int .i64 false)) (.arg 0) =>
    path == [true, true] || path == [true, true, true]
  | .reborrowValid .entry .mut (.slice (.int .i8 false)) (.arg 1) =>
    path == [true, true, true]
  | .sliceDynElemValid .entry (.int .i64 false) (.arg 0) idx =>
    path == [true, true, true] && isSqueezeDiv8 idx
  | .readable .entry (.sliceDynElemPtr .entry (.int .i64 false) (.arg 0) idx) (.int .i64 false) =>
    path == [true, true, true] && isSqueezeDiv8 idx
  | .sliceDynElemValid .entry (.int .i8 false) (.arg 1) idx =>
    path == [true, true, true] && isSqueezeOutIdx idx
  | .writable .entry (.sliceDynElemPtr .entry (.int .i8 false) (.arg 1) idx) (.int .i8 false) val =>
    path == [true, true, true] && isSqueezeOutIdx idx && isSqueezeByte val
  | .checkVal sv ty =>
    match symInferTy squeezeLoopArgTys sv with
    | some ty' => if symTyCompat ty' ty then true else squeezeCheckValExtra path sv ty
    | none => squeezeCheckValExtra path sv ty
  | _ => false

set_option maxRecDepth 4096 in
private theorem squeeze_admitted :
    BodyStaticAdmittedV2 Captured.program Captured.body_1 = true := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem squeeze_entry_summary :
    symTreeSummaryAt squeezeEntryObsChk
      (symExecTreeV2 Captured.body_1 squeezeCuts 60 (initSymFrameV2 1 Captured.body_1) []) =
      some (true, squeezeEntryTree) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem squeeze_step_summary_init :
    symTreeSummaryAt squeezeStepObsChk
      (symExecFromCutStepV2 Captured.body_1 squeezeCuts 120 (squeezeCutFrame true (.arg 3) .entry) []) =
      some (true, squeezeStepTree) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem squeeze_step_summary_iter :
    symTreeSummaryAt squeezeStepObsChk
      (symExecFromCutStepV2 Captured.body_1 squeezeCuts 120 (squeezeCutFrame false (.arg 3) .entry) []) =
      some (true, squeezeStepTree) := rfl

private theorem isConstUsize8_eq {sv : SymValV2} (h : isConstUsize8 sv = true) :
    sv = .conc (usizeVal 8) := by
  cases sv with
  | conc v =>
    cases v with
    | scalar sc =>
      rcases sc with ⟨w, s, bits⟩
      cases w <;> try (change false = true at h; cases h)
      cases s <;> try (change false = true at h; cases h)
      have h8 : bits.toNat = 8 := Nat.eq_of_beq_eq_true h
      have hBv : bits = BitVec.ofNat 128 8 := by
        apply bitVec_eq_of_toNat_eq; rw [h8]; rfl
      subst hBv; rfl
    | _ => change false = true at h; cases h
  | _ => change false = true at h; cases h

private theorem isSqueezeDiv8_eq {sv : SymValV2} (h : isSqueezeDiv8 sv = true) : sv = squeezeDiv8Sv := by
  cases sv with
  | binOp op l r =>
    cases op <;> try (change false = true at h; cases h)
    cases l with
    | arg j =>
      cases j with | zero => change false = true at h; cases h | succ j =>
      cases j with | zero => change false = true at h; cases h | succ j =>
      cases j with | zero => change false = true at h; cases h | succ j =>
      cases j with | succ _ => change false = true at h; cases h | zero =>
      rw [isConstUsize8_eq h]
    | _ => change false = true at h; cases h
  | _ => change false = true at h; cases h

private theorem isSqueezeRem8_eq {sv : SymValV2} (h : isSqueezeRem8 sv = true) : sv = squeezeRem8Sv := by
  cases sv with
  | binOp op l r =>
    cases op <;> try (change false = true at h; cases h)
    cases l with
    | arg j =>
      cases j with | zero => change false = true at h; cases h | succ j =>
      cases j with | zero => change false = true at h; cases h | succ j =>
      cases j with | zero => change false = true at h; cases h | succ j =>
      cases j with | succ _ => change false = true at h; cases h | zero =>
      rw [isConstUsize8_eq h]
    | _ => change false = true at h; cases h
  | _ => change false = true at h; cases h

private theorem isSqueezeShift_eq {sv : SymValV2} (h : isSqueezeShift sv = true) : sv = squeezeShiftSv := by
  cases sv with
  | binOp op l r =>
    cases op <;> try (change false = true at h; cases h)
    have hp := (Bool.and_eq_true _ _).mp h
    rw [isConstUsize8_eq hp.1, isSqueezeRem8_eq hp.2]
  | _ => change false = true at h; cases h

private theorem isSqueezeLane_eq {sv : SymValV2} (h : isSqueezeLane sv = true) : sv = squeezeLaneSv := by
  cases sv with
  | load m ptr pt =>
    cases m <;> try (change false = true at h; cases h)
    cases ptr with
    | sliceDynElemPtr m2 et2 sl2 idx2 =>
      cases m2 <;> try (change false = true at h; cases h)
      cases et2 with
      | int w2 s2 =>
        cases w2 <;> try (change false = true at h; cases h)
        cases s2 <;> try (change false = true at h; cases h)
        cases sl2 with
        | arg j =>
          cases j with | succ _ => change false = true at h; cases h | zero =>
          cases pt with
          | int w s =>
            cases w <;> try (change false = true at h; cases h)
            cases s <;> try (change false = true at h; cases h)
            rw [isSqueezeDiv8_eq h]
          | _ => change false = true at h; cases h
        | _ => change false = true at h; cases h
      | _ => change false = true at h; cases h
    | _ => change false = true at h; cases h
  | _ => change false = true at h; cases h

private theorem isSqueezeShr_eq {sv : SymValV2} (h : isSqueezeShr sv = true) : sv = squeezeShrSv := by
  cases sv with
  | binOp op l r =>
    cases op <;> try (change false = true at h; cases h)
    have hp := (Bool.and_eq_true _ _).mp h
    rw [isSqueezeLane_eq hp.1, isSqueezeShift_eq hp.2]
  | _ => change false = true at h; cases h

private theorem isSqueezeByte_eq {sv : SymValV2} (h : isSqueezeByte sv = true) : sv = squeezeByteSv := by
  cases sv with
  | intCast ct x =>
    cases ct with
    | int w s =>
      cases w <;> try (change false = true at h; cases h)
      cases s <;> try (change false = true at h; cases h)
      rw [isSqueezeShr_eq h]
    | _ => change false = true at h; cases h
  | _ => change false = true at h; cases h

private theorem isSqueezeOutIdx_eq {sv : SymValV2} (h : isSqueezeOutIdx sv = true) : sv = squeezeOutIdxSv := by
  cases sv with
  | binOp op l r =>
    cases op <;> try (change false = true at h; cases h)
    cases l with
    | arg j1 =>
      cases j1 with | zero => change false = true at h; cases h | succ j1 =>
      cases j1 with | zero => change false = true at h; cases h | succ j1 =>
      cases j1 with | succ _ => change false = true at h; cases h | zero =>
      cases r with
      | arg j2 =>
        cases j2 with | zero => change false = true at h; cases h | succ j2 =>
        cases j2 with | zero => change false = true at h; cases h | succ j2 =>
        cases j2 with | zero => change false = true at h; cases h | succ j2 =>
        cases j2 with | succ _ => change false = true at h; cases h | zero =>
        rfl
      | _ => change false = true at h; cases h
    | _ => change false = true at h; cases h
  | _ => change false = true at h; cases h

private theorem isSqueezeDivLtLen_eq {sv : SymValV2} (h : isSqueezeDivLtLen sv = true) :
    sv = .binOp .lt squeezeDiv8Sv (.sliceLen (.arg 0)) := by
  cases sv with
  | binOp op l r =>
    cases op <;> try (change false = true at h; cases h)
    cases r with
    | sliceLen sl =>
      cases sl with
      | arg j =>
        cases j with | succ _ => change false = true at h; cases h | zero =>
        rw [isSqueezeDiv8_eq h]
      | _ => change false = true at h; cases h
    | _ => change false = true at h; cases h
  | _ => change false = true at h; cases h

private theorem squeeze_verified (q : Query) (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    ∃ (stPtr outPtr : PtrVal) (stLen outLen : UInt64) (off : ScalarVal)
      (st : List UInt64) (out0 : List UInt8) (cm1 : CallerMemory),
      q.args = [.slicePtr stPtr stLen, .slicePtr outPtr outLen, .scalar off] ∧
      readU64Slice q.callerMem stPtr stLen.toNat = some st ∧
      readByteSlice q.callerMem outPtr outLen.toNat = some out0 ∧
      WellFormedV2 (entryProgForBody Captured.program 1) q ∧
      returnsExact Captured.program 1 q ⟨.unit, cm1⟩ ∧
      readByteSlice cm1 outPtr outLen.toNat = some (specSqueezeBlockAt st out0 off.bits.toNat) ∧
      (∀ aid, outPtr.allocId = some aid →
        untouchedOutside q.callerMem cm1 aid
          outPtr.offsetBytes.toNat (outPtr.offsetBytes.toNat + outLen.toNat)) := by
  have hArgTys : (Captured.body_1.locals.drop 1).take Captured.body_1.argumentCount = squeezeArgTys := rfl
  have hMatch : checkArgsMatchV2 q.args squeezeArgTys = true := by rw [← hArgTys]; exact hValid.2.1
  have hRefs0 : refsValidInMemList (entryMemoryWithCaller q.callerMem) squeezeArgTys q.args = true := by
    have hR := hValid.2.2.1; rw [hArgTys] at hR; exact hR
  have hSpans0 : spansPairwiseDisjoint (valueAccessSpansList (entryMemoryWithCaller q.callerMem) squeezeArgTys q.args) = true := by
    have hS := hValid.2.2.2.1; rw [hArgTys] at hS; exact hS
  rcases q with ⟨args, cm⟩
  cases args with | nil => cases hMatch | cons a0 r1 =>
  have hP0 := (Bool.and_eq_true _ _).mp hMatch
  cases r1 with | nil => cases hP0.2 | cons a1 r2 =>
  have hP1 := (Bool.and_eq_true _ _).mp hP0.2
  cases r2 with | nil => cases hP1.2 | cons a2 r3 =>
  have hP2 := (Bool.and_eq_true _ _).mp hP1.2
  cases r3 with | cons _ _ => cases hP2.2 | nil =>
  let ⟨stPtr, stLen, hEqSt, _⟩ := checkValV2_slice_u64_inv hP0.1
  let ⟨outPtr, outLen, hEqOut, _⟩ := checkValV2_slice_u8_inv hP1.1
  let ⟨offBits, hEqOff, hOffLt64, _⟩ := checkValV2_uint_inv hP2.1
  subst hEqSt; subst hEqOut; subst hEqOff
  have hR0 := (Bool.and_eq_true _ _).mp hRefs0
  have hR1 := (Bool.and_eq_true _ _).mp hR0.2
  let ⟨st, hStInv0⟩ := u64SliceInv_of_refValid hValid.1 hR0.1
  let ⟨out0, hOutInv0⟩ := byteSliceInv_of_refValid hValid.1 hR1.1
  have hReadSt0 : readU64Slice cm stPtr stLen.toNat = some st := readU64Slice_of_inv hStInv0
  have hReadOut0 : readByteSlice cm outPtr outLen.toNat = some out0 := readByteSlice_of_inv hOutInv0
  have hDisj : ∀ wAid rAid, outPtr.allocId = some wAid → stPtr.allocId = some rAid →
      0 < outLen.toNat → 0 < stLen.toNat →
      rAid ≠ wAid ∨ outPtr.offsetBytes.toNat + outLen.toNat ≤ stPtr.offsetBytes.toNat ∨
        stPtr.offsetBytes.toNat + 8 * stLen.toNat ≤ outPtr.offsetBytes.toNat := by
    intro wAid rAid hWA hRA hOL hSL
    have hSp : spanDisjoint (false, rAid, stPtr.offsetBytes.toNat, stLen.toNat * 8)
        (true, wAid, outPtr.offsetBytes.toNat, outLen.toNat * 1) = true := by
      change spansPairwiseDisjoint (refAccessSpansList squeezeArgTys
        [.slicePtr stPtr stLen, .slicePtr outPtr outLen, .scalar ⟨.isize, false, offBits⟩]) = true at hSpans0
      dsimp only [refAccessSpansList, refAccessSpans, squeezeArgTys, tyU64, tyU8, tyUsize, layoutOfTyV2] at hSpans0
      rw [hRA, hWA] at hSpans0
      dsimp only [List.append, spansPairwiseDisjoint, spanDisjointWith, Mutability.beq] at hSpans0
      exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hSpans0).1).1
    rw [Nat.mul_one, Nat.mul_comm stLen.toNat 8] at hSp
    exact spanDisjoint_shared_mut_inv hSp (by omega) hOL
  let off : Nat := offBits.toNat
  have hOffLt64' : off < Nat.pow 2 64 := hOffLt64
  have hOffBv : offBits = BitVec.ofNat 128 off := by
    apply bitVec_eq_of_toNat_eq
    rw [bv_toNat_ofNat_of_lt (Nat.lt_trans hOffLt64 (by decide))]
  have hStLenLt64 : stLen.toNat < Nat.pow 2 64 := Proof.Common.u64_toNat_lt stLen
  have hOutLenLt64 : outLen.toNat < Nat.pow 2 64 := Proof.Common.u64_toNat_lt outLen
  have hOutIsize : outLen.toNat < isizeMaxBytes := hOutInv0.2.1
  have hStLenEq : st.length = stLen.toNat := hStInv0.1
  have hOutLenEq : out0.length = outLen.toNat := hOutInv0.1
  have hI63 : isizeMaxBytes = Nat.pow 2 63 := rfl
  have h63 : Nat.pow 2 63 < Nat.pow 2 64 := by decide
  have hPow64 : 1024 < Nat.pow 2 64 := by decide
  let qArgs : List Val := [.slicePtr stPtr stLen, .slicePtr outPtr outLen, .scalar ⟨.isize, false, offBits⟩]
  let base0 := entryMemoryWithCaller cm
  let n0 : Nat := Nat.min 136 (Nat.min (outLen.toNat - off) (8 * stLen.toNat))
  have hN0Le136 : n0 ≤ 136 := nat_min_le_left _ _
  have hN0LeAvail : n0 ≤ outLen.toNat - off := Nat.le_trans (nat_min_le_right _ _) (nat_min_le_left _ _)
  have hN0LeSt8 : n0 ≤ 8 * stLen.toNat := Nat.le_trans (nat_min_le_right _ _) (nat_min_le_right _ _)
  have hN0Lt : ∀ x, x < n0 ↔ x < 136 ∧ x < outLen.toNat - off ∧ x < 8 * stLen.toNat := fun x => by
    dsimp only [n0]; rw [nat_lt_min_iff, nat_lt_min_iff]
  let post : TerminalOut → Prop := fun o =>
    ∃ cm1 : CallerMemory,
      o = .returned ⟨.unit, cm1⟩ ∧
      readByteSlice cm1 outPtr outLen.toNat = some (specSqueezeBlockAt st out0 off) ∧
      (∀ aid, outPtr.allocId = some aid →
        untouchedOutside cm cm1 aid
          outPtr.offsetBytes.toNat (outPtr.offsetBytes.toNat + outLen.toNat))
  let mkLoopArgs (i : Nat) : List Val :=
    [.slicePtr stPtr stLen, .slicePtr outPtr outLen, .scalar ⟨.isize, false, offBits⟩, usizeVal i]
  have hArgEval : ∀ (args' : List Val) (m : MemoryState),
      Trusted.MirSemantics.getElem? args' 0 = some (.slicePtr stPtr stLen) →
      Trusted.MirSemantics.getElem? args' 1 = some (.slicePtr outPtr outLen) →
      Trusted.MirSemantics.getElem? args' 2 = some (.scalar ⟨.isize, false, offBits⟩) →
      (SymValV2.arg 0).evalFrom args' m = some (.slicePtr stPtr stLen) ∧
      (SymValV2.arg 1).evalFrom args' m = some (.slicePtr outPtr outLen) ∧
      (SymValV2.arg 2).evalFrom args' m = some (usizeVal off) ∧
      (SymValV2.sliceLen (.arg 0)).evalFrom args' m = some (usizeVal stLen.toNat) ∧
      (SymValV2.sliceLen (.arg 1)).evalFrom args' m = some (usizeVal outLen.toNat) := by
    intro args' m h0 h1 h2
    have ha0 : (SymValV2.arg 0).evalFrom args' m = some (.slicePtr stPtr stLen) := by
      rw [SymValV2.evalFrom_arg]; exact h0
    have ha1 : (SymValV2.arg 1).evalFrom args' m = some (.slicePtr outPtr outLen) := by
      rw [SymValV2.evalFrom_arg]; exact h1
    have ha2 : (SymValV2.arg 2).evalFrom args' m = some (usizeVal off) := by
      rw [SymValV2.evalFrom_arg, h2]
      change some (Val.scalar ⟨.isize, false, offBits⟩) = some (Val.scalar ⟨.isize, false, BitVec.ofNat 128 off⟩)
      rw [hOffBv]
    exact ⟨ha0, ha1, ha2, eval_sliceLen ha0, eval_sliceLen ha1⟩
  have hCutConc : ∀ (firstIter : Bool) (args1 : List Val) (m1 : MemoryState) (idxSv1 : SymValV2)
      (m2 : MemoryState) (i : Nat),
      off < outLen.toNat →
      Trusted.MirSemantics.getElem? args1 0 = some (.slicePtr stPtr stLen) →
      Trusted.MirSemantics.getElem? args1 1 = some (.slicePtr outPtr outLen) →
      Trusted.MirSemantics.getElem? args1 2 = some (.scalar ⟨.isize, false, offBits⟩) →
      idxSv1.evalFrom args1 m1 = some (usizeVal i) →
      ∃ ls,
        concretizeLocalsV2From args1 m1 (squeezeCutFrame firstIter idxSv1 .entry).locals = some ls ∧
        concretizeLocalsV2From (mkLoopArgs i) m2 (squeezeCutFrame firstIter (.arg 3) .entry).locals = some ls := by
    intro firstIter args1 m1 idxSv1 m2 i hLt h0 h1 h2 hIdx1
    let ⟨ha0, ha1, ha2, hl0, hl1⟩ := hArgEval args1 m1 h0 h1 h2
    let ⟨hb0, hb1, hb2, hlb0, hlb1⟩ := hArgEval (mkLoopArgs i) m2 rfl rfl rfl
    have hSub1 := eval_usize_sub hl1 ha2 hOutLenLt64 (Nat.le_of_lt hLt)
    have hSub2 := eval_usize_sub hlb1 hb2 hOutLenLt64 (Nat.le_of_lt hLt)
    have hIdx2 : (SymValV2.arg 3).evalFrom (mkLoopArgs i) m2 = some (usizeVal i) := by
      rw [SymValV2.evalFrom_arg]; rfl
    have hSame : Anneal.MirSymExec.V2.listMapOpt (SymSlotV2.concretizeFrom args1 m1) (squeezeCutSlots firstIter idxSv1) =
        Anneal.MirSymExec.V2.listMapOpt (SymSlotV2.concretizeFrom (mkLoopArgs i) m2) (squeezeCutSlots firstIter (.arg 3)) := by
      cases firstIter <;>
        (dsimp only [squeezeCutSlots, Anneal.MirSymExec.V2.listMapOpt, List.foldr, SymSlotV2.concretizeFrom]
         try rw [ha0]; try rw [hb0]; try rw [ha1]; try rw [hb1]; try rw [ha2]; try rw [hb2]
         try rw [hSub1]; try rw [hSub2]; try rw [hIdx1]; try rw [hIdx2]
         try rw [hl0]; try rw [hlb0]; try rw [hl1]; try rw [hlb1]; rfl)
    have hEx : ∃ ls, Anneal.MirSymExec.V2.listMapOpt (SymSlotV2.concretizeFrom (mkLoopArgs i) m2)
        (squeezeCutSlots firstIter (.arg 3)) = some ls := by
      cases firstIter
      · dsimp only [squeezeCutSlots, Anneal.MirSymExec.V2.listMapOpt, List.foldr, SymSlotV2.concretizeFrom]
        rw [hb0, hb1, hb2, hSub2, hIdx2, hlb0, hlb1]
        dsimp only
        exact ⟨_, rfl⟩
      · dsimp only [squeezeCutSlots, Anneal.MirSymExec.V2.listMapOpt, List.foldr, SymSlotV2.concretizeFrom]
        rw [hb0, hb1, hb2, hSub2, hIdx2]
        dsimp only
        exact ⟨_, rfl⟩
    let ⟨ls, hLs⟩ := hEx
    refine ⟨ls, ?_, ?_⟩
    · dsimp only [squeezeCutFrame]; rw [concretizeLocalsV2From_binTreeOfList, hSame, hLs]
    · dsimp only [squeezeCutFrame]; rw [concretizeLocalsV2From_binTreeOfList, hLs]
  let Inv (rem : Nat) (s : State) : Prop :=
    off < outLen.toNat ∧
    ∃ (i : Nat) (firstIter : Bool) (curMem : MemoryState) (ls : List LocalSlot),
      i + rem = n0 ∧
      s = stateV2 (frameV2 1 4 0 ls) cm curMem ∧
      memInCallerScope cm curMem ∧
      curMem.allocations.map Allocation.allocId = cm.allocations.map Allocation.allocId ∧
      U64SliceInv curMem false stPtr stLen st ∧
      ByteSliceInv curMem true outPtr outLen (squeezePrefix st out0 off i) ∧
      (∀ aid, outPtr.allocId = some aid →
        untouchedOutside cm ⟨curMem.allocations⟩ aid
          (outPtr.offsetBytes.toNat + off) (outPtr.offsetBytes.toNat + off + i)) ∧
      concretizeLocalsV2From (mkLoopArgs i) curMem (squeezeCutFrame firstIter (.arg 3) .entry).locals = some ls
  let Exit (s : State) : Prop := Inv 0 s
  let nextStop : Nat → State → Prop := fun k s' => match k with | 0 => False | r + 1 => Inv r s' ∨ Exit s'
  have hRunFromHead : ∀ rem s, Inv rem s →
      ∃ fStep, wpUntilOkV2 (entryProgForBody Captured.program 1) (nextStop rem) post fStep s := by
    intro rem s ⟨hLt, i, firstIter, curMem, ls, hSum, hS, hScope, hIds, hStInv, hOutInv, hUnt, hConcLs⟩
    subst hS
    have hILt64 : i < Nat.pow 2 64 := by omega
    let lArgs := mkLoopArgs i
    have hMatchL : checkArgsMatchV2 lArgs squeezeLoopArgTys = true := by
      dsimp only [checkArgsMatchV2, lArgs, mkLoopArgs, squeezeLoopArgTys]
      rw [hP0.1, hP1.1, hP2.1]
      have hCU : checkValV2 (usizeVal i) tyUsize = true := checkValV2_unsigned_of_lt (w := .isize) hILt64
      rw [hCU]; rfl
    let ⟨ha0, ha1, ha2, hl0, hl1⟩ := hArgEval lArgs curMem rfl rfl rfl
    have ha3 : (SymValV2.arg 3).evalFrom lArgs curMem = some (usizeVal i) := by
      rw [SymValV2.evalFrom_arg]; rfl
    have hSubEv : (SymValV2.binOp .sub (.sliceLen (.arg 1)) (.arg 2)).evalFrom lArgs curMem =
        some (usizeVal (outLen.toNat - off)) := eval_usize_sub hl1 ha2 hOutLenLt64 (Nat.le_of_lt hLt)
    have hDivEv : squeezeDiv8Sv.evalFrom lArgs curMem = some (usizeVal (i / 8)) :=
      eval_usize_div ha3 (SymValV2.evalFrom_conc lArgs curMem (usizeVal 8)) hILt64 (by decide) (by decide)
    have hRemEv : squeezeRem8Sv.evalFrom lArgs curMem = some (usizeVal (i % 8)) :=
      eval_usize_rem ha3 (SymValV2.evalFrom_conc lArgs curMem (usizeVal 8)) hILt64 (by decide) (by decide)
    have hShiftEv : squeezeShiftSv.evalFrom lArgs curMem = some (usizeVal (8 * (i % 8))) :=
      eval_usize_mul (SymValV2.evalFrom_conc lArgs curMem (usizeVal 8)) hRemEv (by decide) (by omega) (by omega)
    have hDivLtEv : (SymValV2.binOp .lt squeezeDiv8Sv (.sliceLen (.arg 0))).evalFrom lArgs curMem =
        some (.bool (decide (i / 8 < stLen.toNat))) :=
      eval_usize_lt hDivEv hl0 (by omega) hStLenLt64
    let Hstep : List Bool → Prop := fun path =>
      (path = [true, true] → i < 136 ∧ i < outLen.toNat - off) ∧
      (path = [true, true, true] → i < 136 ∧ i < outLen.toNat - off ∧ i / 8 < stLen.toNat)
    have hByteEval : i / 8 < stLen.toNat →
        squeezeLaneSv.evalFrom lArgs curMem = some (u64Val (listGetD st (i / 8) 0)) ∧
        squeezeShrSv.evalFrom lArgs curMem = some (u64Val (listGetD st (i / 8) 0 >>> UInt64.ofNat (8 * (i % 8)))) ∧
        squeezeByteSv.evalFrom lArgs curMem = some (byteVal (specWordByte (listGetD st (i / 8) 0) (i % 8))) := by
      intro hDivLt
      let ⟨sAid, _, _, _, _, hStDyn, _, hStLd⟩ := u64SliceInv_elemPtr_load hStInv hDivLt
      have hStPtrEv : (SymValV2.sliceDynElemPtr .entry tyU64 (.arg 0) squeezeDiv8Sv).evalFrom lArgs curMem =
          some (.ptr ⟨some sAid, UInt64.ofNat (stPtr.offsetBytes.toNat + 8 * (i / 8)), .isize⟩) := by
        rw [SymValV2.evalFrom_sliceDynElemPtr]; change (match some curMem with | none => none | some ms => match (SymValV2.arg 0).evalFrom lArgs curMem with | none => none | some sv => match squeezeDiv8Sv.evalFrom lArgs curMem with | none => none | some iv => valSliceDynElemPtr? ms tyU64 sv iv) = _; rw [ha0, hDivEv]; exact hStDyn
      have hLaneEv : squeezeLaneSv.evalFrom lArgs curMem = some (u64Val (listGetD st (i / 8) 0)) := by
        rw [SymValV2.evalFrom_load]; change (match some curMem with | none => none | some ms => match (SymValV2.sliceDynElemPtr .entry tyU64 (.arg 0) squeezeDiv8Sv).evalFrom lArgs curMem with | none => none | some pv => valLoadMem? ms tyU64 pv) = _; rw [hStPtrEv]; exact hStLd
      have hShrEv : squeezeShrSv.evalFrom lArgs curMem =
          some (u64Val (listGetD st (i / 8) 0 >>> UInt64.ofNat (8 * (i % 8)))) :=
        eval_u64_shr_usize hLaneEv hShiftEv (by omega)
      have hCastEv : squeezeByteSv.evalFrom lArgs curMem =
          some (byteVal (specWordByte (listGetD st (i / 8) 0) (i % 8))) :=
        eval_cast_u64_to_u8 hShrEv
      exact ⟨hLaneEv, hShrEv, hCastEv⟩
    have hStepObs : ∀ path o, Hstep path → squeezeStepObsChk path o = true →
        symObligationHoldsV2From lArgs curMem o := by
      intro path o hH hChk
      cases o with
      | reborrowValid m rm pt sv =>
        cases m <;> try (change false = true at hChk; cases hChk)
        cases rm with
        | shared =>
          cases pt with
          | slice et =>
            cases et with
            | int w s =>
              cases w <;> try (change false = true at hChk; cases hChk)
              cases s <;> try (change false = true at hChk; cases hChk)
              cases sv with
              | arg j =>
                cases j with | succ _ => change false = true at hChk; cases hChk | zero =>
                exact ⟨curMem, .slicePtr stPtr stLen, rfl, ha0, refValidInMem_shared_of_u64SliceInv hStInv⟩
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
                cases j with | zero => change false = true at hChk; cases hChk | succ j =>
                cases j with | succ _ => change false = true at hChk; cases hChk | zero =>
                exact ⟨curMem, .slicePtr outPtr outLen, rfl, ha1, refValidInMem_mut_of_byteSliceInv hOutInv⟩
              | _ => change false = true at hChk; cases hChk
            | _ => change false = true at hChk; cases hChk
          | _ => change false = true at hChk; cases hChk
      | sliceDynElemValid m et sl idx =>
        cases m <;> try (change false = true at hChk; cases hChk)
        cases et with
        | int w s =>
          cases w with
          | i64 =>
            cases s <;> try (change false = true at hChk; cases hChk)
            cases sl with
            | arg j =>
              cases j with | succ _ => change false = true at hChk; cases hChk | zero =>
              change (path == [true, true, true] && isSqueezeDiv8 idx) = true at hChk
              have hP := (Bool.and_eq_true _ _).mp hChk
              have hInB := hH.2 (beq_iff_eq.mp hP.1)
              rw [isSqueezeDiv8_eq hP.2]
              let ⟨aid, _, _, hAddr, hOffBlt, _, _, _⟩ := u64SliceInv_elemPtr_load hStInv hInB.2.2
              have hNatEq : (BitVec.ofNat 128 (i / 8)).toNat = i / 8 :=
                bv_toNat_ofNat_of_lt (Nat.lt_trans (by omega : i / 8 < Nat.pow 2 64) (by decide))
              refine ⟨curMem, stPtr, stLen, ⟨.isize, false, BitVec.ofNat 128 (i / 8)⟩, aid,
                stPtr.offsetBytes.toNat + 8 * (i / 8), rfl, ha0, hDivEv, rfl, rfl, ?_, hOffBlt⟩
              rw [hNatEq]; exact hAddr
            | _ => change false = true at hChk; cases hChk
          | i8 =>
            cases s <;> try (change false = true at hChk; cases hChk)
            cases sl with
            | arg j =>
              cases j with | zero => change false = true at hChk; cases hChk | succ j =>
              cases j with | succ _ => change false = true at hChk; cases hChk | zero =>
              change (path == [true, true, true] && isSqueezeOutIdx idx) = true at hChk
              have hP := (Bool.and_eq_true _ _).mp hChk
              have hInB := hH.2 (beq_iff_eq.mp hP.1)
              rw [isSqueezeOutIdx_eq hP.2]
              have hOutIdxEv := eval_usize_add ha2 ha3 (by omega : off + i < Nat.pow 2 64)
              let ⟨aid, _, _, hAddr, hOffBlt, _, _, _⟩ := byteSliceInv_elemPtr_load hOutInv (by omega : off + i < outLen.toNat)
              have hNatEq : (BitVec.ofNat 128 (off + i)).toNat = off + i :=
                bv_toNat_ofNat_of_lt (Nat.lt_trans (by omega : off + i < Nat.pow 2 64) (by decide))
              refine ⟨curMem, outPtr, outLen, ⟨.isize, false, BitVec.ofNat 128 (off + i)⟩, aid,
                outPtr.offsetBytes.toNat + (off + i), rfl, ha1, hOutIdxEv, rfl, rfl, ?_, hOffBlt⟩
              rw [hNatEq]; exact hAddr
            | _ => change false = true at hChk; cases hChk
          | _ => change false = true at hChk; cases hChk
        | _ => change false = true at hChk; cases hChk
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
              cases j with | succ _ => change false = true at hChk; cases hChk | zero =>
              cases pt with
              | int w s =>
                cases w <;> try (change false = true at hChk; cases hChk)
                cases s <;> try (change false = true at hChk; cases hChk)
                change (path == [true, true, true] && isSqueezeDiv8 idx2) = true at hChk
                have hP := (Bool.and_eq_true _ _).mp hChk
                have hInB := hH.2 (beq_iff_eq.mp hP.1)
                rw [isSqueezeDiv8_eq hP.2]
                let ⟨sAid, _, _, _, _, hStDyn, hStRead, _⟩ := u64SliceInv_elemPtr_load hStInv hInB.2.2
                have hStPtrEv : (SymValV2.sliceDynElemPtr .entry tyU64 (.arg 0) squeezeDiv8Sv).evalFrom lArgs curMem =
                    some (.ptr ⟨some sAid, UInt64.ofNat (stPtr.offsetBytes.toNat + 8 * (i / 8)), .isize⟩) := by
                  rw [SymValV2.evalFrom_sliceDynElemPtr]; change (match some curMem with | none => none | some ms => match (SymValV2.arg 0).evalFrom lArgs curMem with | none => none | some sv => match squeezeDiv8Sv.evalFrom lArgs curMem with | none => none | some iv => valSliceDynElemPtr? ms tyU64 sv iv) = _; rw [ha0, hDivEv]; exact hStDyn
                exact ⟨curMem, _, u64Val (listGetD st (i / 8) 0), rfl, hStPtrEv, hStRead⟩
              | _ => change false = true at hChk; cases hChk
            | _ => change false = true at hChk; cases hChk
          | _ => change false = true at hChk; cases hChk
        | _ => change false = true at hChk; cases hChk
      | writable m ptr' pt val =>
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
              cases j with | zero => change false = true at hChk; cases hChk | succ j =>
              cases j with | succ _ => change false = true at hChk; cases hChk | zero =>
              cases pt with
              | int w s =>
                cases w <;> try (change false = true at hChk; cases hChk)
                cases s <;> try (change false = true at hChk; cases hChk)
                change (path == [true, true, true] && isSqueezeOutIdx idx2 && isSqueezeByte val) = true at hChk
                have h1 := (Bool.and_eq_true _ _).mp hChk
                have h2 := (Bool.and_eq_true _ _).mp h1.1
                have hInB := hH.2 (beq_iff_eq.mp h2.1)
                rw [isSqueezeOutIdx_eq h2.2, isSqueezeByte_eq h1.2]
                let ⟨_, _, hByteEv⟩ := hByteEval hInB.2.2
                have hOutIdxEv := eval_usize_add ha2 ha3 (by omega : off + i < Nat.pow 2 64)
                let ⟨oAid, hOAid, _, _, _, hOutDyn, _, _⟩ := byteSliceInv_elemPtr_load hOutInv (by omega : off + i < outLen.toNat)
                let ⟨mNext, oAid', hOAid', hWrPtr, _, _, _, _, _⟩ :=
                  byteSliceInv_store (specWordByte (listGetD st (i / 8) 0) (i % 8)) hOutInv (by omega : off + i < outLen.toNat)
                rw [hOAid] at hOAid'; cases hOAid'
                have hOutPtrEv : (SymValV2.sliceDynElemPtr .entry tyU8 (.arg 1) squeezeOutIdxSv).evalFrom lArgs curMem =
                    some (.ptr ⟨some oAid, UInt64.ofNat (outPtr.offsetBytes.toNat + (off + i)), .isize⟩) := by
                  rw [SymValV2.evalFrom_sliceDynElemPtr]; change (match some curMem with | none => none | some ms => match (SymValV2.arg 1).evalFrom lArgs curMem with | none => none | some sv => match squeezeOutIdxSv.evalFrom lArgs curMem with | none => none | some iv => valSliceDynElemPtr? ms tyU8 sv iv) = _; rw [ha1, hOutIdxEv]; exact hOutDyn
                exact ⟨curMem, _, byteVal (specWordByte (listGetD st (i / 8) 0) (i % 8)), mNext,
                  rfl, hOutPtrEv, hByteEv, checkValV2_byteVal _, hWrPtr⟩
              | _ => change false = true at hChk; cases hChk
            | _ => change false = true at hChk; cases hChk
          | _ => change false = true at hChk; cases hChk
        | _ => change false = true at hChk; cases hChk
      | checkVal sv ty =>
        have hExtra : squeezeCheckValExtra path sv ty = true →
            symObligationHoldsV2From lArgs curMem (.checkVal sv ty) := by
          intro hEx
          unfold squeezeCheckValExtra at hEx
          cases hP : (path == [true, true] || path == [true, true, true]) with
          | false => rw [ite_bool_false hP] at hEx; cases hEx
          | true =>
            rw [ite_bool_true hP] at hEx
            cases ty with
            | int w s =>
              cases w with
              | isize =>
                cases s <;> try (change false = true at hEx; cases hEx)
                change (isSqueezeDiv8 sv || isSqueezeRem8 sv || isSqueezeShift sv) = true at hEx
                have hMod64 : intWidthModulus .isize = Nat.pow 2 64 := rfl
                cases h1 : isSqueezeDiv8 sv with
                | true =>
                  rw [isSqueezeDiv8_eq h1]
                  exact ⟨usizeVal (i / 8), hDivEv, checkValV2_unsigned_of_lt (w := .isize) (by omega)⟩
                | false =>
                  rw [h1] at hEx
                  cases h2 : isSqueezeRem8 sv with
                  | true =>
                    rw [isSqueezeRem8_eq h2]
                    exact ⟨usizeVal (i % 8), hRemEv, checkValV2_unsigned_of_lt (w := .isize) (by omega)⟩
                  | false =>
                    rw [h2] at hEx
                    change isSqueezeShift sv = true at hEx
                    rw [isSqueezeShift_eq hEx]
                    exact ⟨usizeVal (8 * (i % 8)), hShiftEv, checkValV2_unsigned_of_lt (w := .isize) (by omega)⟩
              | i64 =>
                cases s <;> try (change false = true at hEx; cases hEx)
                change (path == [true, true, true] && (isSqueezeLane sv || isSqueezeShr sv)) = true at hEx
                have hp := (Bool.and_eq_true _ _).mp hEx
                have hInB := hH.2 (beq_iff_eq.mp hp.1)
                let ⟨hLaneEv, hShrEv, _⟩ := hByteEval hInB.2.2
                cases h1 : isSqueezeLane sv with
                | true => rw [isSqueezeLane_eq h1]; exact ⟨_, hLaneEv, checkValV2_u64Val _⟩
                | false =>
                  have h2 : isSqueezeShr sv = true := by have := hp.2; rw [h1] at this; exact this
                  rw [isSqueezeShr_eq h2]; exact ⟨_, hShrEv, checkValV2_u64Val _⟩
              | i8 =>
                cases s <;> try (change false = true at hEx; cases hEx)
                change (path == [true, true, true] && isSqueezeByte sv) = true at hEx
                have hp := (Bool.and_eq_true _ _).mp hEx
                have hInB := hH.2 (beq_iff_eq.mp hp.1)
                let ⟨_, _, hByteEv⟩ := hByteEval hInB.2.2
                rw [isSqueezeByte_eq hp.2]; exact ⟨_, hByteEv, checkValV2_byteVal _⟩
              | _ => change false = true at hEx; cases hEx
            | bool =>
              change isSqueezeDivLtLen sv = true at hEx
              rw [isSqueezeDivLtLen_eq hEx]
              exact ⟨.bool (decide (i / 8 < stLen.toNat)), hDivLtEv, rfl⟩
            | _ => change false = true at hEx; cases hEx
        dsimp only [squeezeStepObsChk] at hChk
        cases hInf : symInferTy squeezeLoopArgTys sv with
        | some ty' =>
          rw [hInf] at hChk
          change (if symTyCompat ty' ty then true else squeezeCheckValExtra path sv ty) = true at hChk
          cases hComp : symTyCompat ty' ty with
          | true =>
            let ⟨v, hEv, hC⟩ := symInferTy_sound (base := curMem) hMatchL hInf
            exact ⟨v, hEv, checkValV2_of_symTyCompat hC hComp⟩
          | false =>
            rw [ite_bool_false hComp] at hChk
            exact hExtra hChk
        | none =>
          rw [hInf] at hChk
          exact hExtra hChk
      | _ => change false = true at hChk; cases hChk
    let onCB : BasicBlockId → FrameState → MemoryState → Prop := fun _ fr m' => nextStop rem (stateV2 fr cm m')
    have hRetPath : ∀ path, Hstep path → ¬ (i < 136 ∧ i < outLen.toNat - off ∧ i / 8 < stLen.toNat) →
        SymTreeHoldsPath (entryProgForBody Captured.program 1) ⟨lArgs, cm⟩ curMem post
          onCB (fun _ _ _ _ _ _ => False) Hstep (.ret .unit (.conc .unit) [] .entry) path := by
      intro path hHp hNotIn
      have hNotLtN0 : ¬ i < n0 := fun h => by
        let ⟨h1, h2, h3⟩ := (hN0Lt i).mp h
        exact hNotIn ⟨h1, h2, by omega⟩
      have hIEqN0 : i = n0 := by omega
      have hExt : extractCallerMemory cm curMem = ⟨curMem.allocations⟩ :=
        extractCallerMemory_of_same_allocIds hValid.1 hIds
      refine ⟨hHp, curMem, .unit, rfl, rfl, rfl, rfl, ⟨curMem.allocations⟩, ?_, ?_, ?_⟩
      · rw [hExt]
      · have hSpecEq : squeezePrefix st out0 off i = specSqueezeBlockAt st out0 off := by
          rw [hIEqN0]; dsimp only [n0]; rw [← hStLenEq, ← hOutLenEq]
          exact squeezePrefix_eq_specSqueezeBlockAt st out0 off (by rw [hOutLenEq]; exact hLt)
        rw [← hSpecEq]
        exact readByteSlice_of_inv (cm := ⟨curMem.allocations⟩) hOutInv
      · intro aid hAid
        exact untouchedOutside_widen (by omega) (by omega) (hUnt aid hAid)
    have hEq8Zero : squeezeEq8ZeroSv.evalFrom lArgs curMem = some (.bool false) := by
      rw [eval_usize_eq (SymValV2.evalFrom_conc lArgs curMem (usizeVal 8))
        (SymValV2.evalFrom_conc lArgs curMem (usizeVal 0)) (by decide) (by decide)]; rfl
    have hStripped : SymTreeHoldsPath (entryProgForBody Captured.program 1) ⟨lArgs, cm⟩ curMem post
        onCB (fun _ _ _ _ _ _ => False) Hstep squeezeStepTree [] := by
      refine ⟨⟨(fun h => by cases h), (fun h => by cases h)⟩, decide (i < 136),
        eval_usize_lt ha3 (SymValV2.evalFrom_conc lArgs curMem (usizeVal 136)) hILt64 (by decide), ?_, ?_⟩
      · intro hF
        exact hRetPath [false] ⟨(fun h => by cases h), (fun h => by cases h)⟩
          (fun h => by have := of_decide_eq_false hF; exact this h.1)
      · intro hT
        have hLt136 : i < 136 := of_decide_eq_true hT
        refine ⟨⟨(fun h => by cases h), (fun h => by cases h)⟩, decide (i < outLen.toNat - off),
          eval_usize_lt ha3 hSubEv hILt64 (by omega), ?_, ?_⟩
        · intro hF2
          exact hRetPath [true, false] ⟨(fun h => by cases h), (fun h => by cases h)⟩
            (fun h => by have := of_decide_eq_false hF2; exact this h.2.1)
        · intro hT2
          have hLtAvail : i < outLen.toNat - off := of_decide_eq_true hT2
          have hH2 : Hstep [true, true] := ⟨(fun _ => ⟨hLt136, hLtAvail⟩), (fun h => by cases h)⟩
          refine ⟨hH2, hEq8Zero, hH2, decide (i / 8 < stLen.toNat), hDivLtEv, ?_, ?_⟩
          · intro hF3
            exact hRetPath [true, true, false] ⟨(fun h => by cases h), (fun h => by cases h)⟩
              (fun h => by have := of_decide_eq_false hF3; exact this h.2.2)
          · intro hT3
            have hDivLt : i / 8 < stLen.toNat := of_decide_eq_true hT3
            have hH3 : Hstep [true, true, true] := ⟨(fun h => by cases h), (fun _ => ⟨hLt136, hLtAvail, hDivLt⟩)⟩
            have hILtN0 : i < n0 := (hN0Lt i).mpr ⟨hLt136, hLtAvail, by omega⟩
            have hRemPos : ∃ r, rem = r + 1 := by
              cases rem with
              | zero => omega
              | succ r => exact ⟨r, rfl⟩
            let ⟨r, hRemEq⟩ := hRemPos
            have hAssertDiv : (SymValV2.binOp .lt squeezeDiv8Sv (.sliceLen (.arg 0))).evalFrom lArgs curMem = some (.bool true) := by
              rw [hDivLtEv, decide_eq_true hDivLt]
            have hOutIdxEv := eval_usize_add ha2 ha3 (by omega : off + i < Nat.pow 2 64)
            have hAssertOut : (SymValV2.binOp .lt squeezeOutIdxSv (.sliceLen (.arg 1))).evalFrom lArgs curMem = some (.bool true) := by
              rw [eval_usize_lt hOutIdxEv hl1 (by omega) hOutLenLt64, decide_eq_true (by omega)]
            refine ⟨hH3, hEq8Zero, hH3, hAssertDiv, hH3, hEq8Zero, hH3, hAssertOut, hH3, ?_⟩
            let ⟨_, _, hByteEv⟩ := hByteEval hDivLt
            let ⟨oAid, hOAid, _, _, _, hOutDyn, _, _⟩ := byteSliceInv_elemPtr_load hOutInv (by omega : off + i < outLen.toNat)
            let ⟨mNext, oAid', hOAid', hWrPtr, hStore, hIdsStep, hOutInv1, hUStep, hAlEq⟩ :=
              byteSliceInv_store (specWordByte (listGetD st (i / 8) 0) (i % 8)) hOutInv (by omega : off + i < outLen.toNat)
            rw [hOAid] at hOAid'; cases hOAid'
            have hOutPtrEv : (SymValV2.sliceDynElemPtr .entry tyU8 (.arg 1) squeezeOutIdxSv).evalFrom lArgs curMem =
                some (.ptr ⟨some oAid, UInt64.ofNat (outPtr.offsetBytes.toNat + (off + i)), .isize⟩) := by
              rw [SymValV2.evalFrom_sliceDynElemPtr]; change (match some curMem with | none => none | some ms => match (SymValV2.arg 1).evalFrom lArgs curMem with | none => none | some sv => match squeezeOutIdxSv.evalFrom lArgs curMem with | none => none | some iv => valSliceDynElemPtr? ms tyU8 sv iv) = _; rw [ha1, hOutIdxEv]; exact hOutDyn
            have hMemNextEv : squeezeStepMem.evalFrom lArgs curMem = some mNext := by
              rw [SymMemV2.evalFrom_store]; change (match some curMem with | none => none | some ms => match (SymValV2.sliceDynElemPtr .entry tyU8 (.arg 1) squeezeOutIdxSv).evalFrom lArgs curMem with | none => none | some pv => match squeezeByteSv.evalFrom lArgs curMem with | none => none | some vv => valStoreMem? ms tyU8 pv vv) = _; rw [hOutPtrEv, hByteEv]; exact hStore
            have hNextI : (SymValV2.binOp .add (.arg 3) (.conc (usizeVal 1))).evalFrom lArgs curMem = some (usizeVal (i + 1)) :=
              eval_usize_add ha3 (SymValV2.evalFrom_conc lArgs curMem (usizeVal 1)) (by omega)
            let ⟨lsNext, hConcBack, hConcNext⟩ := hCutConc false lArgs curMem
              (.binOp .add (.arg 3) (.conc (usizeVal 1))) mNext (i + 1) hLt rfl rfl rfl hNextI
            have hStInv1 : U64SliceInv mNext false stPtr stLen st := by
              let ⟨aW, hAWFind, _⟩ := hOutInv.2.2.2 oAid hOAid
              exact u64SliceInv_of_untouched_shared hStInv hUStep ⟨aW, hAWFind⟩ hAlEq (fun rAid hRA hSL =>
                match hDisj oAid rAid hOAid hRA (by omega) hSL with
                | Or.inl hNe => Or.inl hNe
                | Or.inr (Or.inl h1) => Or.inr (Or.inl (by omega))
                | Or.inr (Or.inr h2) => Or.inr (Or.inr (by omega)))
            have hScopeNext : memInCallerScope cm mNext := memInCallerScope_writeMemPtrV2 hScope hWrPtr
            have hUntNext : ∀ aid, outPtr.allocId = some aid →
                untouchedOutside cm ⟨mNext.allocations⟩ aid
                  (outPtr.offsetBytes.toNat + off) (outPtr.offsetBytes.toNat + off + (i + 1)) := by
              intro aid hAid
              rw [hOAid] at hAid; cases hAid
              exact untouchedOutside_trans
                (untouchedOutside_widen (Nat.le_refl _) (by omega) (hUnt oAid hOAid))
                (untouchedOutside_widen (by omega) (by omega) hUStep)
            refine ⟨mNext, frameV2 1 4 0 lsNext, hMemNextEv, ?_, ?_⟩
            · dsimp only [SymFrameV2.concretizeFrom, squeezeCutFrame] at hConcBack ⊢
              rw [hConcBack]
            · dsimp only [onCB]; rw [hRemEq]; left
              exact ⟨hLt, i + 1, false, mNext, lsNext, by omega, rfl, hScopeNext,
                hIdsStep.trans hIds, hStInv1, hOutInv1, hUntNext, hConcNext⟩
    have hSumm : symTreeSummaryAt squeezeStepObsChk
        (symExecFromCutStepV2 Captured.body_1 squeezeCuts 120 (squeezeCutFrame firstIter (.arg 3) .entry) []) =
        some (true, squeezeStepTree) := by
      cases firstIter with
      | true => exact squeeze_step_summary_init
      | false => exact squeeze_step_summary_iter
    let ⟨t, hExec, hHolds⟩ := symTreeSummaryAt_sound hSumm hStepObs hStripped
    exact symExecFromCutStepV2_wpUntilOkV2_from
      (p := entryProgForBody Captured.program 1) (body := Captured.body_1)
      (q := ⟨lArgs, cm⟩) (base := curMem) (cuts := squeezeCuts)
      (stop := nextStop rem)
      (post := post) (onCutBlock := onCB) (onCutCall := fun _ _ _ _ _ _ => False)
      hValid.1 hScope
      (fun _ fr m' h => ⟨0, wpUntilV2_stop h⟩)
      (fun _ _ _ _ _ _ h => False.elim h)
      rfl rfl (binTreeOfList_wf _) hConcLs hExec hHolds
  -- Entry symbolic execution
  have hEntryObs : ∀ path o, True → squeezeEntryObsChk path o = true → symObligationHoldsV2From qArgs base0 o := by
    intro path o _ hChk
    let ⟨_, ha1, _, _, _⟩ := hArgEval qArgs base0 rfl rfl rfl
    cases o with
    | reborrowValid m rm pt sv =>
      cases m <;> try (change false = true at hChk; cases hChk)
      cases rm <;> try (change false = true at hChk; cases hChk)
      cases pt with
      | slice et =>
        cases et with
        | int w s =>
          cases w <;> try (change false = true at hChk; cases hChk)
          cases s <;> try (change false = true at hChk; cases hChk)
          cases sv with
          | arg j =>
            cases j with | zero => change false = true at hChk; cases hChk | succ j =>
            cases j with | succ _ => change false = true at hChk; cases hChk | zero =>
            exact ⟨base0, .slicePtr outPtr outLen, rfl, ha1, refValidInMem_shared_of_byteSliceInv hOutInv0⟩
          | _ => change false = true at hChk; cases hChk
        | _ => change false = true at hChk; cases hChk
      | _ => change false = true at hChk; cases hChk
    | checkVal sv ty =>
      dsimp only [squeezeEntryObsChk] at hChk
      cases hInf : symInferTy squeezeArgTys sv with
      | none => rw [hInf] at hChk; cases hChk
      | some ty' =>
        rw [hInf] at hChk
        let ⟨v, hEv, hC⟩ := symInferTy_sound (base := base0) hMatch hInf
        exact ⟨v, hEv, checkValV2_of_symTyCompat hC hChk⟩
    | _ => change false = true at hChk; cases hChk
  let onEntryCB : BasicBlockId → FrameState → MemoryState → Prop := fun _ fr m' => Inv n0 (stateV2 fr cm m')
  have hEntryStripped : SymTreeHoldsPath (entryProgForBody Captured.program 1) ⟨qArgs, cm⟩ base0 post
      onEntryCB (fun _ _ _ _ _ _ => False) (fun _ => True) squeezeEntryTree [] := by
    let ⟨_, _, ha2, _, hl1⟩ := hArgEval qArgs base0 rfl rfl rfl
    refine ⟨trivial, decide (off < outLen.toNat), eval_usize_lt ha2 hl1 hOffLt64' hOutLenLt64, ?_, ?_⟩
    · intro hF
      have hNotLt : ¬ off < out0.length := by rw [hOutLenEq]; exact of_decide_eq_false hF
      have hSpecNo : specSqueezeBlockAt st out0 off = out0 := by
        unfold specSqueezeBlockAt; rw [Proof.Common.ite_prop_false hNotLt]
      refine ⟨trivial, base0, .unit, rfl, rfl, rfl, rfl, cm, ?_, ?_, ?_⟩
      · rw [extractCallerMemory_entry cm hValid.1]
      · rw [hSpecNo]; exact hReadOut0
      · intro aid _; exact untouchedOutside_refl cm aid _ _
    · intro hT
      have hLt : off < outLen.toNat := of_decide_eq_true hT
      let ⟨ls0, hConc0, hConcHead0⟩ := hCutConc true qArgs base0 (.conc (usizeVal 0)) base0 0 hLt rfl rfl rfl rfl
      refine ⟨trivial, base0, frameV2 1 4 0 ls0, rfl, ?_, ?_⟩
      · dsimp only [SymFrameV2.concretizeFrom, squeezeCutFrame] at hConc0 ⊢
        rw [hConc0]
      · exact ⟨hLt, 0, true, base0, ls0, Nat.zero_add n0, rfl, memInCallerScope_entry cm, rfl,
          hStInv0, hOutInv0, fun aid _ => untouchedOutside_refl cm aid _ _, hConcHead0⟩
  let ⟨tEntry, hExecEntry, hHoldsEntry⟩ := symTreeSummaryAt_sound squeeze_entry_summary hEntryObs hEntryStripped
  let ⟨out, ⟨cm1, hOutEq, hRead1, hUnt1⟩, hWf, hNdiv, hBeh, hSat⟩ :=
    exact_of_symCutLoop_countdown
      (p := Captured.program) (defId := 1) (body := Captured.body_1) (q := ⟨qArgs, cm⟩)
      (cuts := squeezeCuts) (entryFuel := 60) (n0 := n0) (Inv := Inv) (Exit := Exit) (post := post)
      rfl squeeze_admitted hValid rfl
      (fun k hk => by
        dsimp only [Captured.body_1] at hk
        cases k with | zero => exact ⟨_, rfl⟩ | succ k =>
        cases k with | zero => exact ⟨_, rfl⟩ | succ k =>
        cases k with | zero => exact ⟨_, rfl⟩ | succ _ => omega)
      hExecEntry (fun _ _ _ h => Or.inl h) hHoldsEntry
      (fun _ h => h)
      (fun r s hInv => hRunFromHead (r + 1) s hInv)
      (fun s hEx => wpUntilV2_to_runsV2 (hRunFromHead 0 s hEx) (fun _ h => False.elim h))
  subst hOutEq
  exact ⟨stPtr, outPtr, stLen, outLen, ⟨.isize, false, offBits⟩, st, out0, cm1,
    rfl, hReadSt0, hReadOut0, hWf, ⟨hNdiv, hBeh, hSat⟩, hRead1, hUnt1⟩

/-! ## Body 0: `keccak::xor_block` -/

private def xorPrefix (st : List UInt64) (blk : List UInt8) : Nat → List UInt64
  | 0 => st
  | k + 1 =>
    Spec.Model.listSet (xorPrefix st blk k) k
      (listGetD st k 0 ^^^ specLittleEndianLane blk k)

private theorem xorPrefix_len (st : List UInt64) (blk : List UInt8) :
    ∀ k, (xorPrefix st blk k).length = st.length
  | 0 => rfl
  | k + 1 => (listSet_length_m _ _ _).trans (xorPrefix_len st blk k)

private theorem xorPrefix_getD (st : List UInt64) (blk : List UInt8) :
    ∀ k idx, idx < st.length →
      listGetD (xorPrefix st blk k) idx 0 =
        if idx < k then listGetD st idx 0 ^^^ specLittleEndianLane blk idx else listGetD st idx 0
  | 0, idx, _ => by rw [Proof.Common.ite_prop_false (Nat.not_lt_zero idx)]; rfl
  | k + 1, idx, hIdx => by
    dsimp only [xorPrefix]
    cases hEq : decide (idx = k) with
    | true =>
      have hI : idx = k := of_decide_eq_true hEq
      subst hI
      rw [listGetD_listSet_eq 0 _ idx _ (by rw [xorPrefix_len]; exact hIdx),
          Proof.Common.ite_prop_true (by omega)]
    | false =>
      have hNe : idx ≠ k := of_decide_eq_false hEq
      rw [listGetD_listSet_ne 0 _ k idx _ hNe, xorPrefix_getD st blk k idx hIdx]
      cases hLt : decide (idx < k) with
      | true =>
        have hP := of_decide_eq_true hLt
        rw [Proof.Common.ite_prop_true hP, Proof.Common.ite_prop_true (by omega)]
      | false =>
        have hP := of_decide_eq_false hLt
        rw [Proof.Common.ite_prop_false hP, Proof.Common.ite_prop_false (by omega)]

private theorem xorPrefix_eq_specXorBlock (st : List UInt64) (blk : List UInt8) :
    xorPrefix st blk (Nat.min 17 (Nat.min st.length (blk.length / 8))) = specXorBlock st blk := by
  unfold specXorBlock
  let n0 := Nat.min 17 (Nat.min st.length (blk.length / 8))
  have hN1 : n0 ≤ 17 := nat_min_le_left _ _
  have hN2 : n0 ≤ st.length := Nat.le_trans (nat_min_le_right _ _) (nat_min_le_left _ _)
  have hN3 : n0 ≤ blk.length / 8 := Nat.le_trans (nat_min_le_right _ _) (nat_min_le_right _ _)
  have hNLt : ∀ x, x < n0 ↔ x < 17 ∧ x < st.length ∧ x < blk.length / 8 := fun x => by
    dsimp only [n0]; rw [nat_lt_min_iff, nat_lt_min_iff]
  let f : Nat → UInt64 := fun i =>
    if (decide (i < RATE_LANES) && decide (8 * i + 7 < blk.length)) = true then
      listGetD st i 0 ^^^ specLittleEndianLane blk i
    else listGetD st i 0
  change xorPrefix st blk n0 = (List.range st.length).map f
  apply list_eq_of_len_getD 0 _ _ (by rw [xorPrefix_len, list_map_range_len])
  intro idx hIdx
  rw [xorPrefix_len] at hIdx
  rw [xorPrefix_getD st blk n0 idx hIdx, listGetD_map_range 0 f st.length idx hIdx]
  dsimp only [f]
  cases h1 : decide (idx < RATE_LANES) with
  | false =>
    have h1' : ¬ idx < 17 := of_decide_eq_false h1
    have hOut : ¬ idx < n0 := by omega
    rw [Proof.Common.ite_prop_false hOut]; rfl
  | true =>
    have h1' : idx < 17 := of_decide_eq_true h1
    cases h2 : decide (8 * idx + 7 < blk.length) with
    | true =>
      have h2' := of_decide_eq_true h2
      have hIn : idx < n0 := (hNLt idx).mpr ⟨h1', hIdx, by omega⟩
      rw [Proof.Common.ite_prop_true hIn]; rfl
    | false =>
      have h2' := of_decide_eq_false h2
      have hOut : ¬ idx < n0 := by omega
      rw [Proof.Common.ite_prop_false hOut]; rfl

private abbrev xorBlockArgTys : List MirTy :=
  [.ref .mut (.slice tyU64), .ref .shared (.slice tyU8)]

private abbrev xorBlockLoopArgTys : List MirTy :=
  [.ref .mut (.slice tyU64), .ref .shared (.slice tyU8), tyUsize]

private abbrev xorBlockCuts : SymCutConfigV2 := ⟨[1], [], []⟩

private abbrev xorBlockCutSlots (firstIter : Bool) (idxSv : SymValV2) : List SymSlotV2 :=
  let slBlk : SymSlotV2 := match firstIter with | true => .uninit tyUsize | false => .val (.sliceLen (.arg 1))
  [ .uninit .unit,                                                      -- 0
    .val (.arg 0),                                                      -- 1: state
    .val (.arg 1),                                                      -- 2: block
    .val idxSv,                                                         -- 3: i
    match firstIter with | true => .uninit .unit | false => .val (.conc .unit), -- 4
    .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,      -- 5..13
    .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,      -- 14..22
    slBlk, .uninit .bool, .dead, .dead, .dead,                          -- 23..27
    slBlk, .uninit .bool, .dead, .dead, .dead,                          -- 28..32
    slBlk, .uninit .bool, .dead, .dead, .dead,                          -- 33..37
    slBlk, .uninit .bool, .dead, .dead, .dead,                          -- 38..42
    slBlk, .uninit .bool, .dead, .dead, .dead,                          -- 43..47
    slBlk, .uninit .bool, .dead, .dead, .dead,                          -- 48..52
    slBlk, .uninit .bool, .dead, .dead, .dead,                          -- 53..57
    slBlk, .uninit .bool,                                               -- 58..59
    .dead, .dead,                                                       -- 60..61
    .uninit (.rawPtr .shared (.slice tyU64)),                           -- 62
    match firstIter with | true => .uninit tyUsize | false => .val (.sliceLen (.arg 0)), -- 63
    .uninit .bool,                                                      -- 64
    .uninit .never,                                                     -- 65
    .dead,                                                              -- 66
    .uninit .never ]                                                    -- 67

private noncomputable def xorBlockCutFrame (firstIter : Bool) (idxSv : SymValV2) (mem : SymMemV2) : SymFrameV2 :=
  ⟨0, 1, 0, binTreeOfList (xorBlockCutSlots firstIter idxSv), mem⟩

private abbrev xorBaseSv : SymValV2 := .binOp .mul (.conc (usizeVal 8)) (.arg 2)

private abbrev xorBlkIdxSv : Nat → SymValV2
  | 0 => xorBaseSv
  | k + 1 => .binOp .add xorBaseSv (.conc (usizeVal (k + 1)))

private abbrev xorBlkByteSv (k : Nat) : SymValV2 :=
  .load .entry (.sliceDynElemPtr .entry tyU8 (.arg 1) (xorBlkIdxSv k)) tyU8

private abbrev xorBlkArrSv : SymValV2 :=
  .array ((List.range 8).map xorBlkByteSv)

private abbrev xorWordSv : SymValV2 :=
  .intFromBytes .little .i64 false xorBlkArrSv

private abbrev xorOldLaneSv : SymValV2 :=
  .load .entry (.sliceDynElemPtr .entry tyU64 (.arg 0) (.arg 2)) tyU64

private abbrev xorNewLaneSv : SymValV2 :=
  .binOp .bitXor xorOldLaneSv xorWordSv

private abbrev xorBlockStepMem : SymMemV2 :=
  .store .entry (.sliceDynElemPtr .entry tyU64 (.arg 0) (.arg 2)) tyU64 xorNewLaneSv

private abbrev xorBlkAsserts : Nat → SymTreeV2 → SymTreeV2
  | 0, leaf => leaf
  | n + 1, leaf =>
    xorBlkAsserts n
      (.assertGuard (.binOp .lt (xorBlkIdxSv n) (.sliceLen (.arg 1))) true [] leaf)

private noncomputable def xorBlockEntryTree : SymTreeV2 :=
  .cutBlock 1 (xorBlockCutFrame true (.conc (usizeVal 0)) .entry) []

private noncomputable def xorBlockStepTree : SymTreeV2 :=
  .splitBool (.binOp .lt (.arg 2) (.conc (usizeVal 17))) []
    (.ret .unit (.conc .unit) [] .entry)
    (.splitBool (.binOp .lt (.arg 2) (.sliceLen (.arg 0))) []
      (.ret .unit (.conc .unit) [] .entry)
      (.splitBool (.binOp .lt (.binOp .add xorBaseSv (.conc (usizeVal 7))) (.sliceLen (.arg 1))) []
        (.ret .unit (.conc .unit) [] .entry)
        (xorBlkAsserts 8
          (.assertGuard (.binOp .lt (.arg 2) (.sliceLen (.arg 0))) true []
            (.cutBlock 1 (xorBlockCutFrame false (.binOp .add (.arg 2) (.conc (usizeVal 1))) xorBlockStepMem) [])))))

private noncomputable def xorBlockEntryObsChk (_path : List Bool) : SymObligationV2 → Bool
  | .checkVal sv ty =>
    match symInferTy xorBlockArgTys sv with
    | some ty' => symTyCompat ty' ty
    | none => false
  | _ => false

private def isXorBase : SymValV2 → Bool
  | .binOp .mul c (.arg 2) => isConstUsize8 c
  | _ => false

private def isXorBlkIdx : SymValV2 → Option Nat
  | .binOp .mul c (.arg 2) => if isConstUsize8 c then some 0 else none
  | .binOp .add b (.conc (.scalar ⟨.isize, false, bits⟩)) =>
    if isXorBase b && bits.toNat < 8 && 0 < bits.toNat then some bits.toNat else none
  | _ => none

private def isXorBlkByte : SymValV2 → Option Nat
  | .load .entry (.sliceDynElemPtr .entry (.int .i8 false) (.arg 1) idx) (.int .i8 false) => isXorBlkIdx idx
  | _ => none

private def isXorBlkArr : SymValV2 → Bool
  | .array [e0, e1, e2, e3, e4, e5, e6, e7] =>
    isXorBlkByte e0 == some 0 && isXorBlkByte e1 == some 1 &&
    isXorBlkByte e2 == some 2 && isXorBlkByte e3 == some 3 &&
    isXorBlkByte e4 == some 4 && isXorBlkByte e5 == some 5 &&
    isXorBlkByte e6 == some 6 && isXorBlkByte e7 == some 7
  | _ => false

private def isXorWord : SymValV2 → Bool
  | .intFromBytes .little .i64 false arr => isXorBlkArr arr
  | _ => false

private def isXorOldLane : SymValV2 → Bool
  | .load .entry (.sliceDynElemPtr .entry (.int .i64 false) (.arg 0) (.arg 2)) (.int .i64 false) => true
  | _ => false

private def isXorNewLane : SymValV2 → Bool
  | .binOp .bitXor l r => isXorOldLane l && isXorWord r
  | _ => false

private def xorBlockCheckValExtra (path : List Bool) (sv : SymValV2) (ty : MirTy) : Bool :=
  if path == [true, true, true] then
    match ty with
    | .int .i8 false => (isXorBlkByte sv).isSome
    | .array (.int .i8 false) n => Nat.beq n 8 && isXorBlkArr sv
    | .int .i64 false => isXorWord sv || isXorOldLane sv || isXorNewLane sv
    | _ => false
  else false

private noncomputable def xorBlockStepObsChk (path : List Bool) : SymObligationV2 → Bool
  | .reborrowValid .entry .shared (.slice (.int .i64 false)) (.arg 0) => path == [true]
  | .reborrowValid .entry .shared (.slice (.int .i8 false)) (.arg 1) =>
    path == [true, true] || path == [true, true, true]
  | .reborrowValid .entry .mut (.slice (.int .i64 false)) (.arg 0) => path == [true, true, true]
  | .sliceDynElemValid .entry (.int .i8 false) (.arg 1) idx =>
    path == [true, true, true] && (isXorBlkIdx idx).isSome
  | .readable .entry (.sliceDynElemPtr .entry (.int .i8 false) (.arg 1) idx) (.int .i8 false) =>
    path == [true, true, true] && (isXorBlkIdx idx).isSome
  | .sliceDynElemValid .entry (.int .i64 false) (.arg 0) (.arg 2) => path == [true, true, true]
  | .readable .entry (.sliceDynElemPtr .entry (.int .i64 false) (.arg 0) (.arg 2)) (.int .i64 false) =>
    path == [true, true, true]
  | .writable .entry (.sliceDynElemPtr .entry (.int .i64 false) (.arg 0) (.arg 2)) (.int .i64 false) val =>
    path == [true, true, true] && isXorNewLane val
  | .checkVal sv ty =>
    match symInferTy xorBlockLoopArgTys sv with
    | some ty' => if symTyCompat ty' ty then true else xorBlockCheckValExtra path sv ty
    | none => xorBlockCheckValExtra path sv ty
  | _ => false

set_option maxRecDepth 4096 in
private theorem xorBlock_admitted :
    BodyStaticAdmittedV2 Captured.program Captured.body_0 = true := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem xorBlock_entry_summary :
    symTreeSummaryAt xorBlockEntryObsChk
      (symExecTreeV2 Captured.body_0 xorBlockCuts 20 (initSymFrameV2 0 Captured.body_0) []) =
      some (true, xorBlockEntryTree) := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem xorBlock_step_summary_init :
    symTreeSummaryAt xorBlockStepObsChk
      (symExecFromCutStepV2 Captured.body_0 xorBlockCuts 200 (xorBlockCutFrame true (.arg 2) .entry) []) =
      some (true, xorBlockStepTree) := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem xorBlock_step_summary_iter :
    symTreeSummaryAt xorBlockStepObsChk
      (symExecFromCutStepV2 Captured.body_0 xorBlockCuts 200 (xorBlockCutFrame false (.arg 2) .entry) []) =
      some (true, xorBlockStepTree) := rfl

private theorem isXorBase_eq {sv : SymValV2} (h : isXorBase sv = true) : sv = xorBaseSv := by
  cases sv with
  | binOp op l r =>
    cases op <;> try (change false = true at h; cases h)
    cases r with
    | arg j =>
      cases j with | zero => change false = true at h; cases h | succ j =>
      cases j with | zero => change false = true at h; cases h | succ j =>
      cases j with | succ _ => change false = true at h; cases h | zero =>
      rw [isConstUsize8_eq h]
    | _ => change false = true at h; cases h
  | _ => change false = true at h; cases h

private theorem isXorBlkIdx_eq {sv : SymValV2} {k : Nat} (h : isXorBlkIdx sv = some k) :
    k < 8 ∧ sv = xorBlkIdxSv k := by
  cases sv with
  | binOp op l r =>
    cases op with
    | mul =>
      cases r with
      | arg j =>
        cases j with | zero => change none = some k at h; cases h | succ j =>
        cases j with | zero => change none = some k at h; cases h | succ j =>
        cases j with | succ _ => change none = some k at h; cases h | zero =>
        change (if isConstUsize8 l then some 0 else none) = some k at h
        cases hc : isConstUsize8 l with
        | false => rw [ite_bool_false hc] at h; cases h
        | true => rw [ite_bool_true hc] at h; cases h; rw [isConstUsize8_eq hc]; exact ⟨by decide, rfl⟩
      | _ => change none = some k at h; cases h
    | add =>
      cases r with
      | conc v =>
        cases v with
        | scalar sc =>
          rcases sc with ⟨w, s, bits⟩
          cases w <;> try (change none = some k at h; cases h)
          cases s <;> try (change none = some k at h; cases h)
          change (if isXorBase l && bits.toNat < 8 && 0 < bits.toNat then some bits.toNat else none) = some k at h
          cases hc : (isXorBase l && decide (bits.toNat < 8) && decide (0 < bits.toNat)) with
          | false => rw [ite_bool_false hc] at h; cases h
          | true =>
            rw [ite_bool_true hc] at h; cases h
            have h1 := (Bool.and_eq_true _ _).mp hc
            have h2 := (Bool.and_eq_true _ _).mp h1.1
            have hLt : bits.toNat < 8 := of_decide_eq_true h2.2
            have hPos : 0 < bits.toNat := of_decide_eq_true h1.2
            have hBv : bits = BitVec.ofNat 128 bits.toNat := by
              apply bitVec_eq_of_toNat_eq
              rw [bv_toNat_ofNat_of_lt (Nat.lt_trans hLt (by decide))]
            rw [isXorBase_eq h2.1]
            refine ⟨hLt, ?_⟩
            cases hN : bits.toNat with
            | zero => omega
            | succ r => rw [hBv, hN]; rfl
        | _ => change none = some k at h; cases h
      | _ => change none = some k at h; cases h
    | _ => change none = some k at h; cases h
  | _ => change none = some k at h; cases h

private theorem isXorBlkByte_eq {sv : SymValV2} {k : Nat} (h : isXorBlkByte sv = some k) :
    k < 8 ∧ sv = xorBlkByteSv k := by
  cases sv with
  | load m ptr pt =>
    cases m <;> try (change none = some k at h; cases h)
    cases ptr with
    | sliceDynElemPtr m2 et2 sl2 idx2 =>
      cases m2 <;> try (change none = some k at h; cases h)
      cases et2 with
      | int w2 s2 =>
        cases w2 <;> try (change none = some k at h; cases h)
        cases s2 <;> try (change none = some k at h; cases h)
        cases sl2 with
        | arg j =>
          cases j with | zero => change none = some k at h; cases h | succ j =>
          cases j with | succ _ => change none = some k at h; cases h | zero =>
          cases pt with
          | int w s =>
            cases w <;> try (change none = some k at h; cases h)
            cases s <;> try (change none = some k at h; cases h)
            let ⟨hLt, hEq⟩ := isXorBlkIdx_eq h
            rw [hEq]; exact ⟨hLt, rfl⟩
          | _ => change none = some k at h; cases h
        | _ => change none = some k at h; cases h
      | _ => change none = some k at h; cases h
    | _ => change none = some k at h; cases h
  | _ => change none = some k at h; cases h

private theorem isXorBlkArr_eq {sv : SymValV2} (h : isXorBlkArr sv = true) : sv = xorBlkArrSv := by
  cases sv with
  | array es =>
    cases es with | nil => cases h | cons e0 es =>
    cases es with | nil => cases h | cons e1 es =>
    cases es with | nil => cases h | cons e2 es =>
    cases es with | nil => cases h | cons e3 es =>
    cases es with | nil => cases h | cons e4 es =>
    cases es with | nil => cases h | cons e5 es =>
    cases es with | nil => cases h | cons e6 es =>
    cases es with | nil => cases h | cons e7 es =>
    cases es with | cons _ _ => cases h | nil =>
    have h7 := (Bool.and_eq_true _ _).mp h
    have h6 := (Bool.and_eq_true _ _).mp h7.1
    have h5 := (Bool.and_eq_true _ _).mp h6.1
    have h4 := (Bool.and_eq_true _ _).mp h5.1
    have h3 := (Bool.and_eq_true _ _).mp h4.1
    have h2 := (Bool.and_eq_true _ _).mp h3.1
    have h1 := (Bool.and_eq_true _ _).mp h2.1
    rw [(isXorBlkByte_eq (beq_iff_eq.mp h1.1)).2, (isXorBlkByte_eq (beq_iff_eq.mp h1.2)).2,
        (isXorBlkByte_eq (beq_iff_eq.mp h2.2)).2, (isXorBlkByte_eq (beq_iff_eq.mp h3.2)).2,
        (isXorBlkByte_eq (beq_iff_eq.mp h4.2)).2, (isXorBlkByte_eq (beq_iff_eq.mp h5.2)).2,
        (isXorBlkByte_eq (beq_iff_eq.mp h6.2)).2, (isXorBlkByte_eq (beq_iff_eq.mp h7.2)).2]
    rfl
  | _ => change false = true at h; cases h

private theorem isXorWord_eq {sv : SymValV2} (h : isXorWord sv = true) : sv = xorWordSv := by
  cases sv with
  | intFromBytes e w s arr =>
    cases e <;> try (change false = true at h; cases h)
    cases w <;> try (change false = true at h; cases h)
    cases s <;> try (change false = true at h; cases h)
    rw [isXorBlkArr_eq h]
  | _ => change false = true at h; cases h

private theorem isXorOldLane_eq {sv : SymValV2} (h : isXorOldLane sv = true) : sv = xorOldLaneSv := by
  cases sv with
  | load m ptr pt =>
    cases m <;> try (change false = true at h; cases h)
    cases ptr with
    | sliceDynElemPtr m2 et2 sl2 idx2 =>
      cases m2 <;> try (change false = true at h; cases h)
      cases et2 with
      | int w2 s2 =>
        cases w2 <;> try (change false = true at h; cases h)
        cases s2 <;> try (change false = true at h; cases h)
        cases sl2 with
        | arg j1 =>
          cases j1 with | succ _ => change false = true at h; cases h | zero =>
          cases idx2 with
          | arg j2 =>
            cases j2 with | zero => change false = true at h; cases h | succ j2 =>
            cases j2 with | zero => change false = true at h; cases h | succ j2 =>
            cases j2 with | succ _ => change false = true at h; cases h | zero =>
            cases pt with
            | int w s =>
              cases w <;> try (change false = true at h; cases h)
              cases s <;> try (change false = true at h; cases h)
              rfl
            | _ => change false = true at h; cases h
          | _ => change false = true at h; cases h
        | _ => change false = true at h; cases h
      | _ => change false = true at h; cases h
    | _ => change false = true at h; cases h
  | _ => change false = true at h; cases h

private theorem isXorNewLane_eq {sv : SymValV2} (h : isXorNewLane sv = true) : sv = xorNewLaneSv := by
  cases sv with
  | binOp op l r =>
    cases op <;> try (change false = true at h; cases h)
    have hp := (Bool.and_eq_true _ _).mp h
    rw [isXorOldLane_eq hp.1, isXorWord_eq hp.2]
  | _ => change false = true at h; cases h

private theorem xorBlock_verified (q : Query) (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    ∃ (stPtr blkPtr : PtrVal) (stLen blkLen : UInt64)
      (st0 : List UInt64) (blk : List UInt8) (cm1 : CallerMemory),
      q.args = [.slicePtr stPtr stLen, .slicePtr blkPtr blkLen] ∧
      readU64Slice q.callerMem stPtr stLen.toNat = some st0 ∧
      readByteSlice q.callerMem blkPtr blkLen.toNat = some blk ∧
      WellFormedV2 (entryProgForBody Captured.program 0) q ∧
      returnsExact Captured.program 0 q ⟨.unit, cm1⟩ ∧
      readU64Slice cm1 stPtr stLen.toNat = some (specXorBlock st0 blk) ∧
      (∀ aid, stPtr.allocId = some aid →
        untouchedOutside q.callerMem cm1 aid
          stPtr.offsetBytes.toNat (stPtr.offsetBytes.toNat + 8 * stLen.toNat)) := by
  have hArgTys : (Captured.body_0.locals.drop 1).take Captured.body_0.argumentCount = xorBlockArgTys := rfl
  have hMatch : checkArgsMatchV2 q.args xorBlockArgTys = true := by rw [← hArgTys]; exact hValid.2.1
  have hRefs0 : refsValidInMemList (entryMemoryWithCaller q.callerMem) xorBlockArgTys q.args = true := by
    have hR := hValid.2.2.1; rw [hArgTys] at hR; exact hR
  have hSpans0 : spansPairwiseDisjoint (valueAccessSpansList (entryMemoryWithCaller q.callerMem) xorBlockArgTys q.args) = true := by
    have hS := hValid.2.2.2.1; rw [hArgTys] at hS; exact hS
  rcases q with ⟨args, cm⟩
  cases args with | nil => cases hMatch | cons a0 r1 =>
  have hP0 := (Bool.and_eq_true _ _).mp hMatch
  cases r1 with | nil => cases hP0.2 | cons a1 r2 =>
  have hP1 := (Bool.and_eq_true _ _).mp hP0.2
  cases r2 with | cons _ _ => cases hP1.2 | nil =>
  let ⟨stPtr, stLen, hEqSt, _⟩ := checkValV2_slice_u64_inv hP0.1
  let ⟨blkPtr, blkLen, hEqBlk, _⟩ := checkValV2_slice_u8_inv hP1.1
  subst hEqSt; subst hEqBlk
  have hR0 := (Bool.and_eq_true _ _).mp hRefs0
  have hR1 := (Bool.and_eq_true _ _).mp hR0.2
  let ⟨st0, hStInv0⟩ := u64SliceInv_of_refValid hValid.1 hR0.1
  let ⟨blk, hBlkInv0⟩ := byteSliceInv_of_refValid hValid.1 hR1.1
  have hReadSt0 : readU64Slice cm stPtr stLen.toNat = some st0 := readU64Slice_of_inv hStInv0
  have hReadBlk0 : readByteSlice cm blkPtr blkLen.toNat = some blk := readByteSlice_of_inv hBlkInv0
  have hDisj : ∀ wAid rAid, stPtr.allocId = some wAid → blkPtr.allocId = some rAid →
      0 < stLen.toNat → 0 < blkLen.toNat →
      rAid ≠ wAid ∨ stPtr.offsetBytes.toNat + 8 * stLen.toNat ≤ blkPtr.offsetBytes.toNat ∨
        blkPtr.offsetBytes.toNat + blkLen.toNat ≤ stPtr.offsetBytes.toNat := by
    intro wAid rAid hWA hRA hSL hBL
    have hSp : spanDisjoint (true, wAid, stPtr.offsetBytes.toNat, stLen.toNat * 8)
        (false, rAid, blkPtr.offsetBytes.toNat, blkLen.toNat * 1) = true := by
      change spansPairwiseDisjoint (refAccessSpansList xorBlockArgTys
        [.slicePtr stPtr stLen, .slicePtr blkPtr blkLen]) = true at hSpans0
      dsimp only [refAccessSpansList, refAccessSpans, xorBlockArgTys, tyU64, tyU8, layoutOfTyV2] at hSpans0
      rw [hWA, hRA] at hSpans0
      dsimp only [List.append, spansPairwiseDisjoint, spanDisjointWith, Mutability.beq] at hSpans0
      exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hSpans0).1).1
    rw [Nat.mul_one, Nat.mul_comm stLen.toNat 8] at hSp
    rcases spanDisjoint_mut_shared_inv hSp (by omega) hBL with hNe | h1 | h2
    · left; exact fun h => hNe h.symm
    · right; left; exact h1
    · right; right; exact h2
  have hStLenLt64 : stLen.toNat < Nat.pow 2 64 := Proof.Common.u64_toNat_lt stLen
  have hBlkLenLt64 : blkLen.toNat < Nat.pow 2 64 := Proof.Common.u64_toNat_lt blkLen
  have hStLenEq : st0.length = stLen.toNat := hStInv0.1
  have hBlkLenEq : blk.length = blkLen.toNat := hBlkInv0.1
  have hI63 : isizeMaxBytes = Nat.pow 2 63 := rfl
  have h63 : Nat.pow 2 63 < Nat.pow 2 64 := by decide
  have hPow64 : 1024 < Nat.pow 2 64 := by decide
  let qArgs : List Val := [.slicePtr stPtr stLen, .slicePtr blkPtr blkLen]
  let base0 := entryMemoryWithCaller cm
  let n0 : Nat := Nat.min 17 (Nat.min stLen.toNat (blkLen.toNat / 8))
  have hN0Le17 : n0 ≤ 17 := nat_min_le_left _ _
  have hN0LeSt : n0 ≤ stLen.toNat := Nat.le_trans (nat_min_le_right _ _) (nat_min_le_left _ _)
  have hN0LeBlk : n0 ≤ blkLen.toNat / 8 := Nat.le_trans (nat_min_le_right _ _) (nat_min_le_right _ _)
  have hN0Lt : ∀ x, x < n0 ↔ x < 17 ∧ x < stLen.toNat ∧ x < blkLen.toNat / 8 := fun x => by
    dsimp only [n0]; rw [nat_lt_min_iff, nat_lt_min_iff]
  let post : TerminalOut → Prop := fun o =>
    ∃ cm1 : CallerMemory,
      o = .returned ⟨.unit, cm1⟩ ∧
      readU64Slice cm1 stPtr stLen.toNat = some (specXorBlock st0 blk) ∧
      (∀ aid, stPtr.allocId = some aid →
        untouchedOutside cm cm1 aid
          stPtr.offsetBytes.toNat (stPtr.offsetBytes.toNat + 8 * stLen.toNat))
  let mkLoopArgs (i : Nat) : List Val :=
    [.slicePtr stPtr stLen, .slicePtr blkPtr blkLen, usizeVal i]
  have hArgEval : ∀ (args' : List Val) (m : MemoryState),
      Trusted.MirSemantics.getElem? args' 0 = some (.slicePtr stPtr stLen) →
      Trusted.MirSemantics.getElem? args' 1 = some (.slicePtr blkPtr blkLen) →
      (SymValV2.arg 0).evalFrom args' m = some (.slicePtr stPtr stLen) ∧
      (SymValV2.arg 1).evalFrom args' m = some (.slicePtr blkPtr blkLen) ∧
      (SymValV2.sliceLen (.arg 0)).evalFrom args' m = some (usizeVal stLen.toNat) ∧
      (SymValV2.sliceLen (.arg 1)).evalFrom args' m = some (usizeVal blkLen.toNat) := by
    intro args' m h0 h1
    have ha0 : (SymValV2.arg 0).evalFrom args' m = some (.slicePtr stPtr stLen) := by
      rw [SymValV2.evalFrom_arg]; exact h0
    have ha1 : (SymValV2.arg 1).evalFrom args' m = some (.slicePtr blkPtr blkLen) := by
      rw [SymValV2.evalFrom_arg]; exact h1
    exact ⟨ha0, ha1, eval_sliceLen ha0, eval_sliceLen ha1⟩
  have hCutConc : ∀ (firstIter : Bool) (args1 : List Val) (m1 : MemoryState) (idxSv1 : SymValV2)
      (m2 : MemoryState) (i : Nat),
      Trusted.MirSemantics.getElem? args1 0 = some (.slicePtr stPtr stLen) →
      Trusted.MirSemantics.getElem? args1 1 = some (.slicePtr blkPtr blkLen) →
      idxSv1.evalFrom args1 m1 = some (usizeVal i) →
      ∃ ls,
        concretizeLocalsV2From args1 m1 (xorBlockCutFrame firstIter idxSv1 .entry).locals = some ls ∧
        concretizeLocalsV2From (mkLoopArgs i) m2 (xorBlockCutFrame firstIter (.arg 2) .entry).locals = some ls := by
    intro firstIter args1 m1 idxSv1 m2 i h0 h1 hIdx1
    let ⟨ha0, ha1, hl0, hl1⟩ := hArgEval args1 m1 h0 h1
    let ⟨hb0, hb1, hlb0, hlb1⟩ := hArgEval (mkLoopArgs i) m2 rfl rfl
    have hIdx2 : (SymValV2.arg 2).evalFrom (mkLoopArgs i) m2 = some (usizeVal i) := by
      rw [SymValV2.evalFrom_arg]; rfl
    have hSame : Anneal.MirSymExec.V2.listMapOpt (SymSlotV2.concretizeFrom args1 m1) (xorBlockCutSlots firstIter idxSv1) =
        Anneal.MirSymExec.V2.listMapOpt (SymSlotV2.concretizeFrom (mkLoopArgs i) m2) (xorBlockCutSlots firstIter (.arg 2)) := by
      cases firstIter <;>
        (dsimp only [xorBlockCutSlots, Anneal.MirSymExec.V2.listMapOpt, List.foldr, SymSlotV2.concretizeFrom]
         try rw [ha0]; try rw [hb0]; try rw [ha1]; try rw [hb1]
         try rw [hIdx1]; try rw [hIdx2]; try rw [hl0]; try rw [hlb0]; try rw [hl1]; try rw [hlb1]; rfl)
    have hEx : ∃ ls, Anneal.MirSymExec.V2.listMapOpt (SymSlotV2.concretizeFrom (mkLoopArgs i) m2)
        (xorBlockCutSlots firstIter (.arg 2)) = some ls := by
      cases firstIter
      · dsimp only [xorBlockCutSlots, Anneal.MirSymExec.V2.listMapOpt, List.foldr, SymSlotV2.concretizeFrom]
        rw [hb0, hb1, hIdx2, hlb0, hlb1]
        dsimp only
        exact ⟨_, rfl⟩
      · dsimp only [xorBlockCutSlots, Anneal.MirSymExec.V2.listMapOpt, List.foldr, SymSlotV2.concretizeFrom]
        rw [hb0, hb1, hIdx2]
        dsimp only
        exact ⟨_, rfl⟩
    let ⟨ls, hLs⟩ := hEx
    refine ⟨ls, ?_, ?_⟩
    · dsimp only [xorBlockCutFrame]; rw [concretizeLocalsV2From_binTreeOfList, hSame, hLs]
    · dsimp only [xorBlockCutFrame]; rw [concretizeLocalsV2From_binTreeOfList, hLs]
  let Inv (rem : Nat) (s : State) : Prop :=
    ∃ (i : Nat) (firstIter : Bool) (curMem : MemoryState) (ls : List LocalSlot),
      i + rem = n0 ∧
      s = stateV2 (frameV2 0 1 0 ls) cm curMem ∧
      memInCallerScope cm curMem ∧
      curMem.allocations.map Allocation.allocId = cm.allocations.map Allocation.allocId ∧
      U64SliceInv curMem true stPtr stLen (xorPrefix st0 blk i) ∧
      ByteSliceInv curMem false blkPtr blkLen blk ∧
      (∀ aid, stPtr.allocId = some aid →
        untouchedOutside cm ⟨curMem.allocations⟩ aid
          stPtr.offsetBytes.toNat (stPtr.offsetBytes.toNat + 8 * i)) ∧
      concretizeLocalsV2From (mkLoopArgs i) curMem (xorBlockCutFrame firstIter (.arg 2) .entry).locals = some ls
  let Exit (s : State) : Prop := Inv 0 s
  let nextStop : Nat → State → Prop := fun k s' => match k with | 0 => False | r + 1 => Inv r s' ∨ Exit s'
  have hRunFromHead : ∀ rem s, Inv rem s →
      ∃ fStep, wpUntilOkV2 (entryProgForBody Captured.program 0) (nextStop rem) post fStep s := by
    intro rem s ⟨i, firstIter, curMem, ls, hSum, hS, hScope, hIds, hStInv, hBlkInv, hUnt, hConcLs⟩
    subst hS
    have hILt64 : i < Nat.pow 2 64 := by omega
    let lArgs := mkLoopArgs i
    have hMatchL : checkArgsMatchV2 lArgs xorBlockLoopArgTys = true := by
      dsimp only [checkArgsMatchV2, lArgs, mkLoopArgs, xorBlockLoopArgTys]
      rw [hP0.1, hP1.1]
      have hCU : checkValV2 (usizeVal i) tyUsize = true := checkValV2_unsigned_of_lt (w := .isize) hILt64
      rw [hCU]; rfl
    let ⟨ha0, ha1, hl0, hl1⟩ := hArgEval lArgs curMem rfl rfl
    have ha2 : (SymValV2.arg 2).evalFrom lArgs curMem = some (usizeVal i) := by
      rw [SymValV2.evalFrom_arg]; rfl
    let Hstep : List Bool → Prop := fun path =>
      path = [true, true, true] → i < 17 ∧ i < stLen.toNat ∧ 8 * i + 7 < blkLen.toNat
    have hBlkIdxEval : ∀ k, i < 17 → k < 8 →
        (xorBlkIdxSv k).evalFrom lArgs curMem = some (usizeVal (8 * i + k)) := by
      intro k hi17 hk8
      have hBase : xorBaseSv.evalFrom lArgs curMem = some (usizeVal (8 * i)) :=
        eval_usize_mul (SymValV2.evalFrom_conc lArgs curMem (usizeVal 8)) ha2 (by decide) hILt64 (by omega)
      cases k with
      | zero => rw [Nat.add_zero]; exact hBase
      | succ r =>
        exact eval_usize_add hBase (SymValV2.evalFrom_conc lArgs curMem (usizeVal (r + 1))) (by omega)
    have hBlkByteEval : ∀ k, i < 17 → 8 * i + 7 < blkLen.toNat → k < 8 →
        (xorBlkByteSv k).evalFrom lArgs curMem = some (byteVal (listGetD blk (8 * i + k) 0)) := by
      intro k hi17 hBlkB hk8
      have hIdxEv := hBlkIdxEval k hi17 hk8
      let ⟨bAid, _, _, _, _, hBDyn, _, hBLd⟩ := byteSliceInv_elemPtr_load hBlkInv (by omega : 8 * i + k < blkLen.toNat)
      have hBPtrEv : (SymValV2.sliceDynElemPtr .entry tyU8 (.arg 1) (xorBlkIdxSv k)).evalFrom lArgs curMem =
          some (.ptr ⟨some bAid, UInt64.ofNat (blkPtr.offsetBytes.toNat + (8 * i + k)), .isize⟩) := by
        rw [SymValV2.evalFrom_sliceDynElemPtr]; change (match some curMem with | none => none | some ms => match (SymValV2.arg 1).evalFrom lArgs curMem with | none => none | some sv => match (xorBlkIdxSv k).evalFrom lArgs curMem with | none => none | some iv => valSliceDynElemPtr? ms tyU8 sv iv) = _; rw [ha1, hIdxEv]; exact hBDyn
      rw [SymValV2.evalFrom_load]; change (match some curMem with | none => none | some ms => match (SymValV2.sliceDynElemPtr .entry tyU8 (.arg 1) (xorBlkIdxSv k)).evalFrom lArgs curMem with | none => none | some pv => valLoadMem? ms tyU8 pv) = _; rw [hBPtrEv]; exact hBLd
    have hLaneEvals : i < 17 → i < stLen.toNat → 8 * i + 7 < blkLen.toNat →
        xorBlkArrSv.evalFrom lArgs curMem =
          some (.array [byteVal (listGetD blk (8 * i + 0) 0), byteVal (listGetD blk (8 * i + 1) 0),
                        byteVal (listGetD blk (8 * i + 2) 0), byteVal (listGetD blk (8 * i + 3) 0),
                        byteVal (listGetD blk (8 * i + 4) 0), byteVal (listGetD blk (8 * i + 5) 0),
                        byteVal (listGetD blk (8 * i + 6) 0), byteVal (listGetD blk (8 * i + 7) 0)]) ∧
        xorWordSv.evalFrom lArgs curMem = some (u64Val (specLittleEndianLane blk i)) ∧
        xorOldLaneSv.evalFrom lArgs curMem = some (u64Val (listGetD st0 i 0)) ∧
        xorNewLaneSv.evalFrom lArgs curMem = some (u64Val (listGetD st0 i 0 ^^^ specLittleEndianLane blk i)) := by
      intro hi17 hiSt hBlkB
      have hC := evalSymValsV2From_cons lArgs curMem
      have hNil : evalSymValsV2From lArgs curMem [] = some [] := rfl
      have hArrEv : xorBlkArrSv.evalFrom lArgs curMem =
          some (.array [byteVal (listGetD blk (8 * i + 0) 0), byteVal (listGetD blk (8 * i + 1) 0),
                        byteVal (listGetD blk (8 * i + 2) 0), byteVal (listGetD blk (8 * i + 3) 0),
                        byteVal (listGetD blk (8 * i + 4) 0), byteVal (listGetD blk (8 * i + 5) 0),
                        byteVal (listGetD blk (8 * i + 6) 0), byteVal (listGetD blk (8 * i + 7) 0)]) := by
        rw [SymValV2.evalFrom_array]
        dsimp only [List.range, List.range.loop, List.map]
        have h8 :=
          hC _ _ _ _ (hBlkByteEval 0 hi17 hBlkB (by decide))
          (hC _ _ _ _ (hBlkByteEval 1 hi17 hBlkB (by decide))
          (hC _ _ _ _ (hBlkByteEval 2 hi17 hBlkB (by decide))
          (hC _ _ _ _ (hBlkByteEval 3 hi17 hBlkB (by decide))
          (hC _ _ _ _ (hBlkByteEval 4 hi17 hBlkB (by decide))
          (hC _ _ _ _ (hBlkByteEval 5 hi17 hBlkB (by decide))
          (hC _ _ _ _ (hBlkByteEval 6 hi17 hBlkB (by decide))
          (hC _ _ _ _ (hBlkByteEval 7 hi17 hBlkB (by decide)) hNil)))))))
        rw [h8]
      have hWordEv : xorWordSv.evalFrom lArgs curMem = some (u64Val (specLittleEndianLane blk i)) := by
        have hArrEv' := hArrEv
        rw [Nat.add_zero] at hArrEv'
        have hW := eval_intFromLeBytes_u64 hArrEv'
        rw [u64_decodeUInt_le_8_eq_specLittleEndianLane blk i] at hW
        exact hW
      let ⟨sAid, _, _, _, _, hStDyn, _, hStLd⟩ := u64SliceInv_elemPtr_load hStInv hiSt
      have hStPtrEv : (SymValV2.sliceDynElemPtr .entry tyU64 (.arg 0) (.arg 2)).evalFrom lArgs curMem =
          some (.ptr ⟨some sAid, UInt64.ofNat (stPtr.offsetBytes.toNat + 8 * i), .isize⟩) := by
        rw [SymValV2.evalFrom_sliceDynElemPtr]; change (match some curMem with | none => none | some ms => match (SymValV2.arg 0).evalFrom lArgs curMem with | none => none | some sv => match (SymValV2.arg 2).evalFrom lArgs curMem with | none => none | some iv => valSliceDynElemPtr? ms tyU64 sv iv) = _; rw [ha0, ha2]; exact hStDyn
      have hOldGet : listGetD (xorPrefix st0 blk i) i 0 = listGetD st0 i 0 := by
        rw [xorPrefix_getD st0 blk i i (by rw [hStLenEq]; exact hiSt),
            Proof.Common.ite_prop_false (Nat.lt_irrefl i)]
      have hOldEv : xorOldLaneSv.evalFrom lArgs curMem = some (u64Val (listGetD st0 i 0)) := by
        rw [SymValV2.evalFrom_load]
        change (match some curMem with | none => none | some ms => match (SymValV2.sliceDynElemPtr .entry tyU64 (.arg 0) (.arg 2)).evalFrom lArgs curMem with | none => none | some pv => valLoadMem? ms tyU64 pv) = _
        rw [hStPtrEv]
        change valLoadMem? curMem tyU64 (.ptr ⟨some sAid, UInt64.ofNat (stPtr.offsetBytes.toNat + 8 * i), .isize⟩) = _
        rw [hStLd, hOldGet]
      have hNewEv : xorNewLaneSv.evalFrom lArgs curMem =
          some (u64Val (listGetD st0 i 0 ^^^ specLittleEndianLane blk i)) :=
        eval_u64_xor hOldEv hWordEv
      exact ⟨hArrEv, hWordEv, hOldEv, hNewEv⟩
    have hStepObs : ∀ path o, Hstep path → xorBlockStepObsChk path o = true →
        symObligationHoldsV2From lArgs curMem o := by
      intro path o hH hChk
      cases o with
      | reborrowValid m rm pt sv =>
        cases m <;> try (change false = true at hChk; cases hChk)
        cases rm with
        | shared =>
          cases pt with
          | slice et =>
            cases et with
            | int w s =>
              cases w with
              | i64 =>
                cases s <;> try (change false = true at hChk; cases hChk)
                cases sv with
                | arg j =>
                  cases j with | succ _ => change false = true at hChk; cases hChk | zero =>
                  exact ⟨curMem, .slicePtr stPtr stLen, rfl, ha0, refValidInMem_shared_of_u64SliceInv hStInv⟩
                | _ => change false = true at hChk; cases hChk
              | i8 =>
                cases s <;> try (change false = true at hChk; cases hChk)
                cases sv with
                | arg j =>
                  cases j with | zero => change false = true at hChk; cases hChk | succ j =>
                  cases j with | succ _ => change false = true at hChk; cases hChk | zero =>
                  exact ⟨curMem, .slicePtr blkPtr blkLen, rfl, ha1, refValidInMem_shared_of_byteSliceInv hBlkInv⟩
                | _ => change false = true at hChk; cases hChk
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
                cases j with | succ _ => change false = true at hChk; cases hChk | zero =>
                exact ⟨curMem, .slicePtr stPtr stLen, rfl, ha0, refValidInMem_mut_of_u64SliceInv hStInv⟩
              | _ => change false = true at hChk; cases hChk
            | _ => change false = true at hChk; cases hChk
          | _ => change false = true at hChk; cases hChk
      | sliceDynElemValid m et sl idx =>
        cases m <;> try (change false = true at hChk; cases hChk)
        cases et with
        | int w s =>
          cases w with
          | i8 =>
            cases s <;> try (change false = true at hChk; cases hChk)
            cases sl with
            | arg j =>
              cases j with | zero => change false = true at hChk; cases hChk | succ j =>
              cases j with | succ _ => change false = true at hChk; cases hChk | zero =>
              change (path == [true, true, true] && (isXorBlkIdx idx).isSome) = true at hChk
              have hP := (Bool.and_eq_true _ _).mp hChk
              have hInB := hH (beq_iff_eq.mp hP.1)
              cases hIdx : isXorBlkIdx idx with
              | none => rw [hIdx] at hP; cases hP.2
              | some k =>
                let ⟨hKLt, hIdxEq⟩ := isXorBlkIdx_eq hIdx
                subst hIdxEq
                have hIdxEv := hBlkIdxEval k hInB.1 hKLt
                let ⟨bAid, _, _, hAddr, hOffBlt, _, _, _⟩ := byteSliceInv_elemPtr_load hBlkInv (by omega : 8 * i + k < blkLen.toNat)
                have hNatEq : (BitVec.ofNat 128 (8 * i + k)).toNat = 8 * i + k :=
                  bv_toNat_ofNat_of_lt (Nat.lt_trans (by omega : 8 * i + k < Nat.pow 2 64) (by decide))
                refine ⟨curMem, blkPtr, blkLen, ⟨.isize, false, BitVec.ofNat 128 (8 * i + k)⟩, bAid,
                  blkPtr.offsetBytes.toNat + (8 * i + k), rfl, ha1, hIdxEv, rfl, rfl, ?_, hOffBlt⟩
                rw [hNatEq]; exact hAddr
            | _ => change false = true at hChk; cases hChk
          | i64 =>
            cases s <;> try (change false = true at hChk; cases hChk)
            cases sl with
            | arg j =>
              cases j with | succ _ => change false = true at hChk; cases hChk | zero =>
              cases idx with
              | arg j2 =>
                cases j2 with | zero => change false = true at hChk; cases hChk | succ j2 =>
                cases j2 with | zero => change false = true at hChk; cases hChk | succ j2 =>
                cases j2 with | succ _ => change false = true at hChk; cases hChk | zero =>
                have hInB := hH (beq_iff_eq.mp hChk)
                let ⟨sAid, _, _, hAddr, hOffBlt, _, _, _⟩ := u64SliceInv_elemPtr_load hStInv hInB.2.1
                have hNatEq : (BitVec.ofNat 128 i).toNat = i :=
                  bv_toNat_ofNat_of_lt (Nat.lt_trans hILt64 (by decide))
                refine ⟨curMem, stPtr, stLen, ⟨.isize, false, BitVec.ofNat 128 i⟩, sAid,
                  stPtr.offsetBytes.toNat + 8 * i, rfl, ha0, ha2, rfl, rfl, ?_, hOffBlt⟩
                rw [hNatEq]; exact hAddr
              | _ => change false = true at hChk; cases hChk
            | _ => change false = true at hChk; cases hChk
          | _ => change false = true at hChk; cases hChk
        | _ => change false = true at hChk; cases hChk
      | readable m ptr' pt =>
        cases m <;> try (change false = true at hChk; cases hChk)
        cases ptr' with
        | sliceDynElemPtr m2 et2 sl2 idx2 =>
          cases m2 <;> try (change false = true at hChk; cases hChk)
          cases et2 with
          | int w2 s2 =>
            cases w2 with
            | i8 =>
              cases s2 <;> try (change false = true at hChk; cases hChk)
              cases sl2 with
              | arg j =>
                cases j with | zero => change false = true at hChk; cases hChk | succ j =>
                cases j with | succ _ => change false = true at hChk; cases hChk | zero =>
                cases pt with
                | int w s =>
                  cases w <;> try (change false = true at hChk; cases hChk)
                  cases s <;> try (change false = true at hChk; cases hChk)
                  change (path == [true, true, true] && (isXorBlkIdx idx2).isSome) = true at hChk
                  have hP := (Bool.and_eq_true _ _).mp hChk
                  have hInB := hH (beq_iff_eq.mp hP.1)
                  cases hIdx : isXorBlkIdx idx2 with
                  | none => rw [hIdx] at hP; cases hP.2
                  | some k =>
                    let ⟨hKLt, hIdxEq⟩ := isXorBlkIdx_eq hIdx
                    subst hIdxEq
                    have hIdxEv := hBlkIdxEval k hInB.1 hKLt
                    let ⟨bAid, _, _, _, _, hBDyn, hBRead, _⟩ := byteSliceInv_elemPtr_load hBlkInv (by omega : 8 * i + k < blkLen.toNat)
                    have hBPtrEv : (SymValV2.sliceDynElemPtr .entry tyU8 (.arg 1) (xorBlkIdxSv k)).evalFrom lArgs curMem =
                        some (.ptr ⟨some bAid, UInt64.ofNat (blkPtr.offsetBytes.toNat + (8 * i + k)), .isize⟩) := by
                      rw [SymValV2.evalFrom_sliceDynElemPtr]; change (match some curMem with | none => none | some ms => match (SymValV2.arg 1).evalFrom lArgs curMem with | none => none | some sv => match (xorBlkIdxSv k).evalFrom lArgs curMem with | none => none | some iv => valSliceDynElemPtr? ms tyU8 sv iv) = _; rw [ha1, hIdxEv]; exact hBDyn
                    exact ⟨curMem, _, byteVal (listGetD blk (8 * i + k) 0), rfl, hBPtrEv, hBRead⟩
                | _ => change false = true at hChk; cases hChk
              | _ => change false = true at hChk; cases hChk
            | i64 =>
              cases s2 <;> try (change false = true at hChk; cases hChk)
              cases sl2 with
              | arg j =>
                cases j with | succ _ => change false = true at hChk; cases hChk | zero =>
                cases idx2 with
                | arg j2 =>
                  cases j2 with | zero => change false = true at hChk; cases hChk | succ j2 =>
                  cases j2 with | zero => change false = true at hChk; cases hChk | succ j2 =>
                  cases j2 with | succ _ => change false = true at hChk; cases hChk | zero =>
                  cases pt with
                  | int w s =>
                    cases w <;> try (change false = true at hChk; cases hChk)
                    cases s <;> try (change false = true at hChk; cases hChk)
                    have hInB := hH (beq_iff_eq.mp hChk)
                    let ⟨sAid, _, _, _, _, hStDyn, hStRead, _⟩ := u64SliceInv_elemPtr_load hStInv hInB.2.1
                    have hStPtrEv : (SymValV2.sliceDynElemPtr .entry tyU64 (.arg 0) (.arg 2)).evalFrom lArgs curMem =
                        some (.ptr ⟨some sAid, UInt64.ofNat (stPtr.offsetBytes.toNat + 8 * i), .isize⟩) := by
                      rw [SymValV2.evalFrom_sliceDynElemPtr]; change (match some curMem with | none => none | some ms => match (SymValV2.arg 0).evalFrom lArgs curMem with | none => none | some sv => match (SymValV2.arg 2).evalFrom lArgs curMem with | none => none | some iv => valSliceDynElemPtr? ms tyU64 sv iv) = _; rw [ha0, ha2]; exact hStDyn
                    exact ⟨curMem, _, u64Val (listGetD (xorPrefix st0 blk i) i 0), rfl, hStPtrEv, hStRead⟩
                  | _ => change false = true at hChk; cases hChk
                | _ => change false = true at hChk; cases hChk
              | _ => change false = true at hChk; cases hChk
            | _ => change false = true at hChk; cases hChk
          | _ => change false = true at hChk; cases hChk
        | _ => change false = true at hChk; cases hChk
      | writable m ptr' pt val =>
        cases m <;> try (change false = true at hChk; cases hChk)
        cases ptr' with
        | sliceDynElemPtr m2 et2 sl2 idx2 =>
          cases m2 <;> try (change false = true at hChk; cases hChk)
          cases et2 with
          | int w2 s2 =>
            cases w2 <;> try (change false = true at hChk; cases hChk)
            cases s2 <;> try (change false = true at hChk; cases hChk)
            cases sl2 with
            | arg j1 =>
              cases j1 with | succ _ => change false = true at hChk; cases hChk | zero =>
              cases idx2 with
              | arg j2 =>
                cases j2 with | zero => change false = true at hChk; cases hChk | succ j2 =>
                cases j2 with | zero => change false = true at hChk; cases hChk | succ j2 =>
                cases j2 with | succ _ => change false = true at hChk; cases hChk | zero =>
                cases pt with
                | int w s =>
                  cases w <;> try (change false = true at hChk; cases hChk)
                  cases s <;> try (change false = true at hChk; cases hChk)
                  change (path == [true, true, true] && isXorNewLane val) = true at hChk
                  have hP := (Bool.and_eq_true _ _).mp hChk
                  have hInB := hH (beq_iff_eq.mp hP.1)
                  rw [isXorNewLane_eq hP.2]
                  let ⟨_, _, _, hNewEv⟩ := hLaneEvals hInB.1 hInB.2.1 hInB.2.2
                  let ⟨sAid, hSAid, _, _, _, hStDyn, _, _⟩ := u64SliceInv_elemPtr_load hStInv hInB.2.1
                  let ⟨mNext, sAid', hSAid', hWrPtr, _, _, _, _⟩ :=
                    u64SliceInv_store (listGetD st0 i 0 ^^^ specLittleEndianLane blk i) hStInv hInB.2.1
                  rw [hSAid] at hSAid'; cases hSAid'
                  have hStPtrEv : (SymValV2.sliceDynElemPtr .entry tyU64 (.arg 0) (.arg 2)).evalFrom lArgs curMem =
                      some (.ptr ⟨some sAid, UInt64.ofNat (stPtr.offsetBytes.toNat + 8 * i), .isize⟩) := by
                    rw [SymValV2.evalFrom_sliceDynElemPtr]; change (match some curMem with | none => none | some ms => match (SymValV2.arg 0).evalFrom lArgs curMem with | none => none | some sv => match (SymValV2.arg 2).evalFrom lArgs curMem with | none => none | some iv => valSliceDynElemPtr? ms tyU64 sv iv) = _; rw [ha0, ha2]; exact hStDyn
                  exact ⟨curMem, _, u64Val (listGetD st0 i 0 ^^^ specLittleEndianLane blk i), mNext,
                    rfl, hStPtrEv, hNewEv, checkValV2_u64Val _, hWrPtr⟩
                | _ => change false = true at hChk; cases hChk
              | _ => change false = true at hChk; cases hChk
            | _ => change false = true at hChk; cases hChk
          | _ => change false = true at hChk; cases hChk
        | _ => change false = true at hChk; cases hChk
      | checkVal sv ty =>
        have hExtra : xorBlockCheckValExtra path sv ty = true →
            symObligationHoldsV2From lArgs curMem (.checkVal sv ty) := by
          intro hEx
          unfold xorBlockCheckValExtra at hEx
          cases hP : (path == [true, true, true]) with
          | false => rw [ite_bool_false hP] at hEx; cases hEx
          | true =>
            rw [ite_bool_true hP] at hEx
            have hInB := hH (beq_iff_eq.mp hP)
            let ⟨hArrEv, hWordEv, hOldEv, hNewEv⟩ := hLaneEvals hInB.1 hInB.2.1 hInB.2.2
            cases ty with
            | int w s =>
              cases w with
              | i8 =>
                cases s <;> try (change false = true at hEx; cases hEx)
                cases hB : isXorBlkByte sv with
                | none => change (isXorBlkByte sv).isSome = true at hEx; rw [hB] at hEx; cases hEx
                | some k =>
                  let ⟨hKLt, hEq⟩ := isXorBlkByte_eq hB
                  subst hEq
                  exact ⟨_, hBlkByteEval k hInB.1 hInB.2.2 hKLt, checkValV2_byteVal _⟩
              | i64 =>
                cases s <;> try (change false = true at hEx; cases hEx)
                change (isXorWord sv || isXorOldLane sv || isXorNewLane sv) = true at hEx
                cases h1 : isXorWord sv with
                | true => rw [isXorWord_eq h1]; exact ⟨_, hWordEv, checkValV2_u64Val _⟩
                | false =>
                  rw [h1] at hEx
                  cases h2 : isXorOldLane sv with
                  | true => rw [isXorOldLane_eq h2]; exact ⟨_, hOldEv, checkValV2_u64Val _⟩
                  | false =>
                    rw [h2] at hEx
                    change isXorNewLane sv = true at hEx
                    rw [isXorNewLane_eq hEx]; exact ⟨_, hNewEv, checkValV2_u64Val _⟩
              | _ => change false = true at hEx; cases hEx
            | array et n =>
              cases et with
              | int w s =>
                cases w <;> try (change false = true at hEx; cases hEx)
                cases s <;> try (change false = true at hEx; cases hEx)
                change (Nat.beq n 8 && isXorBlkArr sv) = true at hEx
                have hp := (Bool.and_eq_true _ _).mp hEx
                have h8 : n = 8 := Nat.eq_of_beq_eq_true hp.1
                subst h8
                rw [isXorBlkArr_eq hp.2]
                refine ⟨_, hArrEv, ?_⟩
                rw [checkValV2_array_eq]
                dsimp only [List.length, Nat.beq, checkValUniformV2]
                repeat rw [checkValV2_byteVal]
                rfl
              | _ => change false = true at hEx; cases hEx
            | _ => change false = true at hEx; cases hEx
        dsimp only [xorBlockStepObsChk] at hChk
        cases hInf : symInferTy xorBlockLoopArgTys sv with
        | some ty' =>
          rw [hInf] at hChk
          change (if symTyCompat ty' ty then true else xorBlockCheckValExtra path sv ty) = true at hChk
          cases hComp : symTyCompat ty' ty with
          | true =>
            let ⟨v, hEv, hC⟩ := symInferTy_sound (base := curMem) hMatchL hInf
            exact ⟨v, hEv, checkValV2_of_symTyCompat hC hComp⟩
          | false =>
            rw [ite_bool_false hComp] at hChk
            exact hExtra hChk
        | none =>
          rw [hInf] at hChk
          exact hExtra hChk
      | _ => change false = true at hChk; cases hChk
    let onCB : BasicBlockId → FrameState → MemoryState → Prop := fun _ fr m' => nextStop rem (stateV2 fr cm m')
    have hRetPath : ∀ path, Hstep path → ¬ (i < 17 ∧ i < stLen.toNat ∧ 8 * i + 7 < blkLen.toNat) →
        SymTreeHoldsPath (entryProgForBody Captured.program 0) ⟨lArgs, cm⟩ curMem post
          onCB (fun _ _ _ _ _ _ => False) Hstep (.ret .unit (.conc .unit) [] .entry) path := by
      intro path hHp hNotIn
      have hNotLtN0 : ¬ i < n0 := fun h => by
        let ⟨h1, h2, h3⟩ := (hN0Lt i).mp h
        exact hNotIn ⟨h1, h2, by omega⟩
      have hIEqN0 : i = n0 := by omega
      have hExt : extractCallerMemory cm curMem = ⟨curMem.allocations⟩ :=
        extractCallerMemory_of_same_allocIds hValid.1 hIds
      refine ⟨hHp, curMem, .unit, rfl, rfl, rfl, rfl, ⟨curMem.allocations⟩, ?_, ?_, ?_⟩
      · rw [hExt]
      · have hSpecEq : xorPrefix st0 blk i = specXorBlock st0 blk := by
          rw [hIEqN0]; dsimp only [n0]; rw [← hStLenEq, ← hBlkLenEq]
          exact xorPrefix_eq_specXorBlock st0 blk
        rw [← hSpecEq]
        exact readU64Slice_of_inv (cm := ⟨curMem.allocations⟩) hStInv
      · intro aid hAid
        exact untouchedOutside_widen (Nat.le_refl _) (by omega) (hUnt aid hAid)
    have hStripped : SymTreeHoldsPath (entryProgForBody Captured.program 0) ⟨lArgs, cm⟩ curMem post
        onCB (fun _ _ _ _ _ _ => False) Hstep xorBlockStepTree [] := by
      refine ⟨(fun h => by cases h), decide (i < 17),
        eval_usize_lt ha2 (SymValV2.evalFrom_conc lArgs curMem (usizeVal 17)) hILt64 (by decide), ?_, ?_⟩
      · intro hF
        exact hRetPath [false] (fun h => by cases h) (fun h => by have := of_decide_eq_false hF; exact this h.1)
      · intro hT
        have hi17 : i < 17 := of_decide_eq_true hT
        refine ⟨(fun h => by cases h), decide (i < stLen.toNat),
          eval_usize_lt ha2 hl0 hILt64 hStLenLt64, ?_, ?_⟩
        · intro hF2
          exact hRetPath [true, false] (fun h => by cases h) (fun h => by have := of_decide_eq_false hF2; exact this h.2.1)
        · intro hT2
          have hiSt : i < stLen.toNat := of_decide_eq_true hT2
          have hBaseEv : xorBaseSv.evalFrom lArgs curMem = some (usizeVal (8 * i)) :=
            eval_usize_mul (SymValV2.evalFrom_conc lArgs curMem (usizeVal 8)) ha2 (by decide) hILt64 (by omega)
          have hAdd7Ev : (SymValV2.binOp .add xorBaseSv (.conc (usizeVal 7))).evalFrom lArgs curMem =
              some (usizeVal (8 * i + 7)) :=
            eval_usize_add hBaseEv (SymValV2.evalFrom_conc lArgs curMem (usizeVal 7)) (by omega)
          refine ⟨(fun h => by cases h), decide (8 * i + 7 < blkLen.toNat),
            eval_usize_lt hAdd7Ev hl1 (by omega) hBlkLenLt64, ?_, ?_⟩
          · intro hF3
            exact hRetPath [true, true, false] (fun h => by cases h)
              (fun h => by have := of_decide_eq_false hF3; exact this h.2.2)
          · intro hT3
            have hBlkB : 8 * i + 7 < blkLen.toNat := of_decide_eq_true hT3
            have hH3 : Hstep [true, true, true] := fun _ => ⟨hi17, hiSt, hBlkB⟩
            have hILtN0 : i < n0 := (hN0Lt i).mpr ⟨hi17, hiSt, by omega⟩
            have hRemPos : ∃ r, rem = r + 1 := by
              cases rem with
              | zero => omega
              | succ r => exact ⟨r, rfl⟩
            let ⟨r, hRemEq⟩ := hRemPos
            have hAssertStep : ∀ (n : Nat) (leaf : SymTreeV2), n ≤ 8 →
                SymTreeHoldsPath (entryProgForBody Captured.program 0) ⟨lArgs, cm⟩ curMem post
                  onCB (fun _ _ _ _ _ _ => False) Hstep leaf [true, true, true] →
                SymTreeHoldsPath (entryProgForBody Captured.program 0) ⟨lArgs, cm⟩ curMem post
                  onCB (fun _ _ _ _ _ _ => False) Hstep (xorBlkAsserts n leaf) [true, true, true] := by
              intro n
              induction n with
              | zero => intro leaf _ hL; exact hL
              | succ m ih =>
                intro leaf hm hL
                apply ih _ (by omega)
                have hLtM : (SymValV2.binOp .lt (xorBlkIdxSv m) (.sliceLen (.arg 1))).evalFrom lArgs curMem =
                    some (.bool true) := by
                  rw [eval_usize_lt (hBlkIdxEval m hi17 (by omega)) hl1 (by omega) hBlkLenLt64,
                      decide_eq_true (by omega)]
                exact ⟨hH3, hLtM, hL⟩
            change SymTreeHoldsPath (entryProgForBody Captured.program 0) ⟨lArgs, cm⟩ curMem post
              onCB (fun _ _ _ _ _ _ => False) Hstep
              (xorBlkAsserts 8 (.assertGuard (.binOp .lt (.arg 2) (.sliceLen (.arg 0))) true []
                (.cutBlock 1 (xorBlockCutFrame false (.binOp .add (.arg 2) (.conc (usizeVal 1))) xorBlockStepMem) [])))
              [true, true, true]
            apply hAssertStep 8 _ (Nat.le_refl 8)
            have hAssertSt : (SymValV2.binOp .lt (.arg 2) (.sliceLen (.arg 0))).evalFrom lArgs curMem = some (.bool true) := by
              rw [eval_usize_lt ha2 hl0 hILt64 hStLenLt64, decide_eq_true hiSt]
            refine ⟨hH3, hAssertSt, hH3, ?_⟩
            let ⟨_, _, _, hNewEv⟩ := hLaneEvals hi17 hiSt hBlkB
            let ⟨sAid, hSAid, _, _, _, hStDyn, _, _⟩ := u64SliceInv_elemPtr_load hStInv hiSt
            let ⟨mNext, sAid', hSAid', hWrPtr, hStore, hIdsStep, hStInv1, hUStep⟩ :=
              u64SliceInv_store (listGetD st0 i 0 ^^^ specLittleEndianLane blk i) hStInv hiSt
            rw [hSAid] at hSAid'; cases hSAid'
            have hStPtrEv : (SymValV2.sliceDynElemPtr .entry tyU64 (.arg 0) (.arg 2)).evalFrom lArgs curMem =
                some (.ptr ⟨some sAid, UInt64.ofNat (stPtr.offsetBytes.toNat + 8 * i), .isize⟩) := by
              rw [SymValV2.evalFrom_sliceDynElemPtr]; change (match some curMem with | none => none | some ms => match (SymValV2.arg 0).evalFrom lArgs curMem with | none => none | some sv => match (SymValV2.arg 2).evalFrom lArgs curMem with | none => none | some iv => valSliceDynElemPtr? ms tyU64 sv iv) = _; rw [ha0, ha2]; exact hStDyn
            have hMemNextEv : xorBlockStepMem.evalFrom lArgs curMem = some mNext := by
              rw [SymMemV2.evalFrom_store]; change (match some curMem with | none => none | some ms => match (SymValV2.sliceDynElemPtr .entry tyU64 (.arg 0) (.arg 2)).evalFrom lArgs curMem with | none => none | some pv => match xorNewLaneSv.evalFrom lArgs curMem with | none => none | some vv => valStoreMem? ms tyU64 pv vv) = _; rw [hStPtrEv, hNewEv]; exact hStore
            have hNextI : (SymValV2.binOp .add (.arg 2) (.conc (usizeVal 1))).evalFrom lArgs curMem = some (usizeVal (i + 1)) :=
              eval_usize_add ha2 (SymValV2.evalFrom_conc lArgs curMem (usizeVal 1)) (by omega)
            let ⟨lsNext, hConcBack, hConcNext⟩ := hCutConc false lArgs curMem
              (.binOp .add (.arg 2) (.conc (usizeVal 1))) mNext (i + 1) rfl rfl hNextI
            have hBlkInv1 : ByteSliceInv mNext false blkPtr blkLen blk := by
              let ⟨aW, hAWFind, _⟩ := hStInv.2.2.2 sAid hSAid
              exact byteSliceInv_of_untouched_shared hBlkInv hUStep ⟨aW, hAWFind⟩ (fun rAid hRA hBL =>
                match hDisj sAid rAid hSAid hRA (by omega) hBL with
                | Or.inl hNe => Or.inl hNe
                | Or.inr (Or.inl h1) => Or.inr (Or.inl (by omega))
                | Or.inr (Or.inr h2) => Or.inr (Or.inr (by omega)))
            have hScopeNext : memInCallerScope cm mNext := memInCallerScope_writeMemPtrV2 hScope hWrPtr
            have hUntNext : ∀ aid, stPtr.allocId = some aid →
                untouchedOutside cm ⟨mNext.allocations⟩ aid
                  stPtr.offsetBytes.toNat (stPtr.offsetBytes.toNat + 8 * (i + 1)) := by
              intro aid hAid
              rw [hSAid] at hAid; cases hAid
              exact untouchedOutside_trans
                (untouchedOutside_widen (Nat.le_refl _) (by omega) (hUnt sAid hSAid))
                (untouchedOutside_widen (by omega) (by omega) hUStep)
            refine ⟨mNext, frameV2 0 1 0 lsNext, hMemNextEv, ?_, ?_⟩
            · dsimp only [SymFrameV2.concretizeFrom, xorBlockCutFrame] at hConcBack ⊢
              rw [hConcBack]
            · dsimp only [onCB]; rw [hRemEq]; left
              exact ⟨i + 1, false, mNext, lsNext, by omega, rfl, hScopeNext,
                hIdsStep.trans hIds, hStInv1, hBlkInv1, hUntNext, hConcNext⟩
    have hSumm : symTreeSummaryAt xorBlockStepObsChk
        (symExecFromCutStepV2 Captured.body_0 xorBlockCuts 200 (xorBlockCutFrame firstIter (.arg 2) .entry) []) =
        some (true, xorBlockStepTree) := by
      cases firstIter with
      | true => exact xorBlock_step_summary_init
      | false => exact xorBlock_step_summary_iter
    let ⟨t, hExec, hHolds⟩ := symTreeSummaryAt_sound hSumm hStepObs hStripped
    exact symExecFromCutStepV2_wpUntilOkV2_from
      (p := entryProgForBody Captured.program 0) (body := Captured.body_0)
      (q := ⟨lArgs, cm⟩) (base := curMem) (cuts := xorBlockCuts)
      (stop := nextStop rem)
      (post := post) (onCutBlock := onCB) (onCutCall := fun _ _ _ _ _ _ => False)
      hValid.1 hScope
      (fun _ fr m' h => ⟨0, wpUntilV2_stop h⟩)
      (fun _ _ _ _ _ _ h => False.elim h)
      rfl rfl (binTreeOfList_wf _) hConcLs hExec hHolds
  -- Entry symbolic execution
  have hEntryObs : ∀ path o, True → xorBlockEntryObsChk path o = true → symObligationHoldsV2From qArgs base0 o := by
    intro path o _ hChk
    cases o with
    | checkVal sv ty =>
      dsimp only [xorBlockEntryObsChk] at hChk
      cases hInf : symInferTy xorBlockArgTys sv with
      | none => rw [hInf] at hChk; cases hChk
      | some ty' =>
        rw [hInf] at hChk
        let ⟨v, hEv, hC⟩ := symInferTy_sound (base := base0) hMatch hInf
        exact ⟨v, hEv, checkValV2_of_symTyCompat hC hChk⟩
    | _ => change false = true at hChk; cases hChk
  let onEntryCB : BasicBlockId → FrameState → MemoryState → Prop := fun _ fr m' => Inv n0 (stateV2 fr cm m')
  have hEntryStripped : SymTreeHoldsPath (entryProgForBody Captured.program 0) ⟨qArgs, cm⟩ base0 post
      onEntryCB (fun _ _ _ _ _ _ => False) (fun _ => True) xorBlockEntryTree [] := by
    let ⟨ls0, hConc0, hConcHead0⟩ := hCutConc true qArgs base0 (.conc (usizeVal 0)) base0 0 rfl rfl rfl
    refine ⟨trivial, base0, frameV2 0 1 0 ls0, rfl, ?_, ?_⟩
    · dsimp only [SymFrameV2.concretizeFrom, xorBlockCutFrame] at hConc0 ⊢
      rw [hConc0]
    · exact ⟨0, true, base0, ls0, Nat.zero_add n0, rfl, memInCallerScope_entry cm, rfl,
        hStInv0, hBlkInv0, fun aid _ => untouchedOutside_refl cm aid _ _, hConcHead0⟩
  let ⟨tEntry, hExecEntry, hHoldsEntry⟩ := symTreeSummaryAt_sound xorBlock_entry_summary hEntryObs hEntryStripped
  let ⟨out, ⟨cm1, hOutEq, hRead1, hUnt1⟩, hWf, hNdiv, hBeh, hSat⟩ :=
    exact_of_symCutLoop_countdown
      (p := Captured.program) (defId := 0) (body := Captured.body_0) (q := ⟨qArgs, cm⟩)
      (cuts := xorBlockCuts) (entryFuel := 20) (n0 := n0) (Inv := Inv) (Exit := Exit) (post := post)
      rfl xorBlock_admitted hValid rfl
      (fun k hk => by
        dsimp only [Captured.body_0] at hk
        cases k with | zero => exact ⟨_, rfl⟩ | succ k =>
        cases k with | zero => exact ⟨_, rfl⟩ | succ _ => omega)
      hExecEntry (fun _ _ _ h => Or.inl h) hHoldsEntry
      (fun _ h => h)
      (fun r s hInv => hRunFromHead (r + 1) s hInv)
      (fun s hEx => wpUntilV2_to_runsV2 (hRunFromHead 0 s hEx) (fun _ h => False.elim h))
  subst hOutEq
  exact ⟨stPtr, blkPtr, stLen, blkLen, st0, blk, cm1,
    rfl, hReadSt0, hReadBlk0, hWf, ⟨hNdiv, hBeh, hSat⟩, hRead1, hUnt1⟩

/-! ## Top-Level Unit Verification Theorem -/

set_option maxRecDepth 4096 in
private theorem program_no_unsafe_call : programHasUnsafeCallV2 Captured.program = false := rfl

private theorem program_unique_ids : bodiesHaveUniqueIdentities Captured.program.bodies = true := rfl

private theorem xorBlock_wf : ∀ q, ValidEntryArgsV2 Captured.body_0 q →
    WellFormedV2 (entryProgForBody Captured.program 0) q := fun q hV => by
  rcases xorBlock_verified q hV with ⟨_, _, _, _, _, _, _, _, _, _, hWf, _, _, _⟩; exact hWf

private theorem squeeze_wf : ∀ q, ValidEntryArgsV2 Captured.body_1 q →
    WellFormedV2 (entryProgForBody Captured.program 1) q := fun q hV => by
  rcases squeeze_verified q hV with ⟨_, _, _, _, _, _, _, _, _, _, _, hWf, _, _, _⟩; exact hWf

private theorem copyInto_wf : ∀ q, ValidEntryArgsV2 Captured.body_2 q →
    WellFormedV2 (entryProgForBody Captured.program 2) q := fun q hV => by
  rcases copyInto_verified q hV with ⟨_, _, _, _, _, _, _, _, _, _, _, hWf, _, _, _⟩; exact hWf

public theorem verify : Expected.claim := by
  unfold Expected.claim UnitTheoremV2 ProgramVerifiedV2 BodyVerifiedWithCallSafetyV2
  rw [program_no_unsafe_call]
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl, program_unique_ids, ?_, ?_⟩
  · intro defId body hGet
    cases defId with
    | zero =>
      have hEq : body = Captured.body_0 := Option.some.inj hGet.symm; subst hEq
      exact bodyVerifiedV2_of_wf hGet xorBlock_admitted xorBlock_wf
    | succ d1 => cases d1 with
    | zero =>
      have hEq : body = Captured.body_1 := Option.some.inj hGet.symm; subst hEq
      exact bodyVerifiedV2_of_wf hGet squeeze_admitted squeeze_wf
    | succ d2 => cases d2 with
    | zero =>
      have hEq : body = Captured.body_2 := Option.some.inj hGet.symm; subst hEq
      exact bodyVerifiedV2_of_wf hGet copyInto_admitted copyInto_wf
    | succ _ => change none = some body at hGet; cases hGet
  · refine ⟨⟨0, Captured.body_0, rfl, rfl, fun q hV => ?_⟩,
            ⟨1, Captured.body_1, rfl, rfl, fun q hV => ?_⟩,
            ⟨2, Captured.body_2, rfl, rfl, fun q hV => ?_⟩⟩
    · rcases xorBlock_verified q hV with ⟨stPtr, blkPtr, stLen, blkLen, st0, blk, cm1, hA, hR1, hR2, _, hRet, hR3, hU⟩
      exact ⟨stPtr, blkPtr, stLen, blkLen, st0, blk, cm1, hA, hR1, hR2, hRet, hR3, hU⟩
    · rcases squeeze_verified q hV with ⟨stPtr, outPtr, stLen, outLen, off, st, out0, cm1, hA, hR1, hR2, _, hRet, hR3, hU⟩
      exact ⟨stPtr, outPtr, stLen, outLen, off, st, out0, cm1, hA, hR1, hR2, hRet, hR3, hU⟩
    · rcases copyInto_verified q hV with ⟨dstPtr, srcPtr, dstLen, srcLen, off, dst0, src, cm1, hA, hR1, hR2, _, hRet, hR3, hU⟩
      exact ⟨dstPtr, srcPtr, dstLen, srcLen, off, dst0, src, cm1, hA, hR1, hR2, hRet, hR3, hU⟩

end Proof

end
