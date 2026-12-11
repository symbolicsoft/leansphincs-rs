module
prelude
public import Expected
import Proof.Common

public section

/-!
# Proof: Keccak-f[1600] Permutation (`units/keccak_f`)

Proves total correctness, memory safety, memory framing (`untouchedOutside`),
and exact equivalence to `Spec.Model` (matching `ethereum/lean-sphincs`
`formal/Scheme/Keccak.lean`) for all 6 functions of Keccak-f[1600]:
- `keccak::keccak_rc` (`Captured.body_0`)
- `keccak::keccak_theta` (`Captured.body_1`)
- `keccak::keccak_rho_pi` (`Captured.body_2`)
- `keccak::keccak_chi_iota` (`Captured.body_3`)
- `keccak::keccak_round` (`Captured.body_4`)
- `keccak::keccak_f` (`Captured.body_5`)
-/

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Spec.Model
open Anneal.InitLemmas Anneal.MirWp Anneal.MirSymExec.V2 Anneal.LoopInvV2 Anneal.CallSummaryV2 Anneal.SccSharding
open Proof.Common

/-! ## Pure `UInt64` & State Lemmas -/

private theorem u64_xor_assoc (a b c : UInt64) : (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  apply uint64_eq_of_toNat_eq
  change (a.toBitVec ^^^ b.toBitVec ^^^ c.toBitVec).toNat =
    (a.toBitVec ^^^ (b.toBitVec ^^^ c.toBitVec)).toNat
  rw [BitVec.xor_assoc]

private theorem listSet_length {α : Type} :
    ∀ (xs : List α) (i : Nat) (v : α), (Spec.Model.listSet xs i v).length = xs.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: rest, i + 1, v => congrArg Nat.succ (listSet_length rest i v)

private theorem foldl_listSet_len {α β : Type} (f : α → Nat) (g : α → β) :
    ∀ (idxs : List α) (acc : List β),
      (idxs.foldl (fun b i => Spec.Model.listSet b (f i) (g i)) acc).length = acc.length
  | [], _ => rfl
  | i :: rest, acc => by
    dsimp only [List.foldl]
    rw [foldl_listSet_len f g rest, listSet_length]

private theorem state_len_theta (s : List UInt64) : (specKeccakTheta s).length = 25 := rfl
private theorem state_len_rhoPi (s : List UInt64) : (specKeccakRhoPi s).length = 25 :=
  foldl_listSet_len specKeccakPi (fun i => specRot64 (listGetD s i 0) (listGetD specKeccakRho i 0))
    (List.range 25) (List.replicate 25 0)
private theorem state_len_chiIota (s : List UInt64) (rc : UInt64) : (specKeccakChiIota s rc).length = 25 :=
  listSet_length _ 0 _
private theorem state_len_round (s : List UInt64) (rc : UInt64) : (specKeccakRound s rc).length = 25 :=
  state_len_chiIota _ rc

private theorem list_take_succ_getD {α : Type} (d : α) :
    ∀ (xs : List α) (k : Nat), k < xs.length →
      xs.take (k + 1) = xs.take k ++ [listGetD xs k d]
  | [], _, hk => by cases hk
  | x :: rest, 0, _ => rfl
  | x :: rest, k + 1, hk => by
    dsimp only [List.take, listGetD, List.cons_append]
    rw [list_take_succ_getD d rest k (Nat.lt_of_succ_lt_succ hk)]

private theorem list_foldl_append_single {α β : Type} (f : β → α → β) (init : β) (y : α) :
    ∀ xs : List α, (xs ++ [y]).foldl f init = f (xs.foldl f init) y
  | [] => rfl
  | x :: rest => list_foldl_append_single f (f init x) y rest

private theorem foldl_take_succ_rc (s0 : List UInt64) {k : Nat} (hk : k < 24) :
    (specKeccakRC.take (k + 1)).foldl specKeccakRound s0 =
      specKeccakRound ((specKeccakRC.take k).foldl specKeccakRound s0) (listGetD specKeccakRC k 0) := by
  have hLen : specKeccakRC.length = 24 := rfl
  rw [list_take_succ_getD 0 specKeccakRC k (by rw [hLen]; exact hk)]
  exact list_foldl_append_single specKeccakRound s0 (listGetD specKeccakRC k 0) (specKeccakRC.take k)

private theorem foldl_rc_len (s0 : List UInt64) (hLen : s0.length = 25) :
    ∀ rs : List UInt64, (rs.foldl specKeccakRound s0).length = 25
  | [] => hLen
  | r :: rest => foldl_rc_len (specKeccakRound s0 r) (state_len_round s0 r) rest

private theorem listGetD_rc_ge24 {r : Nat} (hGe : 24 ≤ r) : listGetD specKeccakRC r 0 = 0 := by
  rcases Nat.exists_eq_add_of_le hGe with ⟨m, rfl⟩
  have hEq : 24 + m = m + 24 := Nat.add_comm 24 m
  rw [hEq]
  rfl

private abbrev rcSwitchTargets : SwitchTargets :=
  match (Captured.body_0.basicBlocks[0]'(by decide)).terminator with
  | .switchInt _ ts => ts
  | _ => ⟨[], 0⟩

private theorem evalSwitchBranches_rc_ge24 {bits : BitVec 128}
    (hLt64 : bits.toNat < Nat.pow 2 64) (hGe : 24 ≤ bits.toNat) :
    evalSwitchBranches .isize bits rcSwitchTargets.otherwise rcSwitchTargets.branches = .ok 1 := by
  have hTrunc : truncateBits .isize bits = bits := truncateBits_of_toNat_lt hLt64
  have hNe : ∀ k : Nat, k < 24 → (bits == BitVec.ofNat 128 k) = false := by
    intro k hk
    cases h : (bits == BitVec.ofNat 128 k) with
    | false => rfl
    | true =>
      have hEq : bits = BitVec.ofNat 128 k := beq_iff_eq.mp h
      have hNat : bits.toNat = (BitVec.ofNat 128 k).toNat := congrArg BitVec.toNat hEq
      rw [bv_toNat_ofNat_of_lt (Nat.lt_trans hk (by decide))] at hNat
      omega
  have hStep : ∀ (k : Nat) (tgt : BasicBlockId) (rest : List (BitVec 128 × BasicBlockId)),
      k < 24 →
      evalSwitchBranches .isize bits 1 ((BitVec.ofNat 128 k, tgt) :: rest) =
        evalSwitchBranches .isize bits 1 rest := by
    intro k tgt rest hk
    have hKTrunc : truncateBits .isize (BitVec.ofNat 128 k) = BitVec.ofNat 128 k :=
      truncateBits_of_toNat_lt (by rw [bv_toNat_ofNat_of_lt (Nat.lt_trans hk (by decide))]; exact Nat.lt_trans hk (by decide))
    change (if (truncateBits .isize (BitVec.ofNat 128 k) != BitVec.ofNat 128 k) = true then .error .unsupported
      else if (truncateBits .isize bits == truncateBits .isize (BitVec.ofNat 128 k)) = true then .ok tgt
      else evalSwitchBranches .isize bits 1 rest) = evalSwitchBranches .isize bits 1 rest
    rw [hKTrunc, hTrunc]
    rw [ite_bool_false (b := (BitVec.ofNat 128 k != BitVec.ofNat 128 k)) (by dsimp only [bne]; rw [beq_self_eq_true]; rfl)]
    rw [ite_bool_false (hNe k hk)]
  change evalSwitchBranches .isize bits 1
    [(0#128, 25), (1#128, 24), (2#128, 23), (3#128, 22), (4#128, 21), (5#128, 20), (6#128, 19),
     (7#128, 18), (8#128, 17), (9#128, 16), (10#128, 15), (11#128, 14), (12#128, 13),
     (13#128, 12), (14#128, 11), (15#128, 10), (16#128, 9), (17#128, 8), (18#128, 7),
     (19#128, 6), (20#128, 5), (21#128, 4), (22#128, 3), (23#128, 2)] = .ok 1
  rw [hStep 0 _ _ (by decide), hStep 1 _ _ (by decide), hStep 2 _ _ (by decide), hStep 3 _ _ (by decide),
      hStep 4 _ _ (by decide), hStep 5 _ _ (by decide), hStep 6 _ _ (by decide), hStep 7 _ _ (by decide),
      hStep 8 _ _ (by decide), hStep 9 _ _ (by decide), hStep 10 _ _ (by decide), hStep 11 _ _ (by decide),
      hStep 12 _ _ (by decide), hStep 13 _ _ (by decide), hStep 14 _ _ (by decide), hStep 15 _ _ (by decide),
      hStep 16 _ _ (by decide), hStep 17 _ _ (by decide), hStep 18 _ _ (by decide), hStep 19 _ _ (by decide),
      hStep 20 _ _ (by decide), hStep 21 _ _ (by decide), hStep 22 _ _ (by decide), hStep 23 _ _ (by decide)]
  rfl

/-! ## Body 0: `keccak::keccak_rc` -/

set_option maxRecDepth 4096 in
private theorem keccakRc_admitted :
    BodyStaticAdmittedV2 Captured.program Captured.body_0 = true := rfl

set_option maxRecDepth 4096 in
private theorem keccakRc_clean_leaf :
    bodyIsCleanLeafV2 Captured.body_0 = true := rfl

private theorem keccakRc_wp_at_ret {p : Program} {cm : CallerMemory} {base : MemoryState}
    {rBits : BitVec 128}
    (hBody : Trusted.MirSemantics.getElem? p.bodies 0 = some Captured.body_0)
    (hRLt : rBits.toNat < Nat.pow 2 64) :
    let args : List Val := [.scalar ⟨.isize, false, rBits⟩]
    let expected := u64Val (listGetD specKeccakRC rBits.toNat 0)
    ∃ fuel, wpReachV2 p
      (fun s => ∃ ls, s = stateV2 (frameV2 0 26 0 ls) cm base ∧
        Trusted.MirSemantics.getElem? ls 0 = some (.immediate (some expected)) ∧
        deallocateFrameLocalsV2 base ls = .ok base)
      fuel
      (stateV2 (frameV2 0 0 0 (initLocalsLoop Captured.body_0 args 0 Captured.body_0.locals)) cm base) := by
  intro args expected
  have hS0 : evalStepV2 p (stateV2 (frameV2 0 0 0 [.immediate none, .immediate (some (.scalar ⟨.isize, false, rBits⟩))]) cm base) =
      .step (stateV2 (frameV2 0 0 1 [.immediate none, .immediate (some (.scalar ⟨.isize, false, rBits⟩))]) cm base) := by
    unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl
  have hArm : ∀ (bbIdx : Nat) (rc : UInt64),
      evalStepV2 p (stateV2 (frameV2 0 0 1 [.immediate none, .immediate (some (.scalar ⟨.isize, false, rBits⟩))]) cm base) =
        .step (stateV2 (frameV2 0 bbIdx 0 [.immediate none, .immediate (some (.scalar ⟨.isize, false, rBits⟩))]) cm base) →
      evalStepV2 p (stateV2 (frameV2 0 bbIdx 0 [.immediate none, .immediate (some (.scalar ⟨.isize, false, rBits⟩))]) cm base) =
        .step (stateV2 (frameV2 0 bbIdx 1 [.immediate (some (u64Val rc)), .immediate (some (.scalar ⟨.isize, false, rBits⟩))]) cm base) →
      evalStepV2 p (stateV2 (frameV2 0 bbIdx 1 [.immediate (some (u64Val rc)), .immediate (some (.scalar ⟨.isize, false, rBits⟩))]) cm base) =
        .step (stateV2 (frameV2 0 26 0 [.immediate (some (u64Val rc)), .immediate (some (.scalar ⟨.isize, false, rBits⟩))]) cm base) →
      expected = u64Val rc →
      ∃ fuel, wpReachV2 p
        (fun s => ∃ ls, s = stateV2 (frameV2 0 26 0 ls) cm base ∧
          Trusted.MirSemantics.getElem? ls 0 = some (.immediate (some expected)) ∧
          deallocateFrameLocalsV2 base ls = .ok base)
        fuel
        (stateV2 (frameV2 0 0 0 (initLocalsLoop Captured.body_0 args 0 Captured.body_0.locals)) cm base) := by
    intro bbIdx rc hSw hSet hGoto hExp
    rw [hExp]
    exact ⟨4, wpUntilV2_step_eq hS0 (wpUntilV2_step_eq hSw (wpUntilV2_step_eq hSet
      (wpUntilV2_step_eq hGoto (wpUntilV2_stop ⟨_, rfl, rfl, rfl⟩))))⟩
  have hBvEq : ∀ k : Nat, rBits.toNat = k → rBits = BitVec.ofNat 128 k := by
    intro k hk
    apply bitVec_eq_of_toNat_eq
    rw [bv_toNat_ofNat_of_lt (by rw [← hk]; exact Nat.lt_trans hRLt (by decide))]
    exact hk
  have hStepSw : ∀ (tgt : Nat),
      evalSwitchBranches .isize rBits rcSwitchTargets.otherwise rcSwitchTargets.branches = .ok tgt →
      evalStepV2 p (stateV2 (frameV2 0 0 1 [.immediate none, .immediate (some (.scalar ⟨.isize, false, rBits⟩))]) cm base) =
        .step (stateV2 (frameV2 0 tgt 0 [.immediate none, .immediate (some (.scalar ⟨.isize, false, rBits⟩))]) cm base) := by
    intro tgt hTgt
    unfold evalStepV2; dsimp only [stateV2, frameV2, activeFrameBody]; rw [hBody]
    change attachCallers [] (evalTerminatorV2 Captured.body_0 (Captured.body_0.basicBlocks[0]'(by decide))
      (frameV2 0 0 1 [.immediate none, .immediate (some (.scalar ⟨.isize, false, rBits⟩))]) base cm
      p.panicStrategy p.hasLocalPanicHandler p.overflowChecks) = _
    unfold evalTerminatorV2
    change attachCallers [] (match evalSwitchBranches .isize rBits rcSwitchTargets.otherwise rcSwitchTargets.branches with
      | .error k => .fault k
      | .ok target => jumpToBlock (frameV2 0 0 1 [.immediate none, .immediate (some (.scalar ⟨.isize, false, rBits⟩))]) base cm target) = _
    rw [hTgt]; rfl
  cases hN : rBits.toNat with
  | zero => exact hArm 25 0x0000000000000001 (hStepSw 25 (by rw [hBvEq 0 hN]; rfl)) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by dsimp only [expected]; rw [hN]; rfl)
  | succ r1 => cases r1 with
  | zero => exact hArm 24 0x0000000000008082 (hStepSw 24 (by rw [hBvEq 1 hN]; rfl)) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by dsimp only [expected]; rw [hN]; rfl)
  | succ r2 => cases r2 with
  | zero => exact hArm 23 0x800000000000808A (hStepSw 23 (by rw [hBvEq 2 hN]; rfl)) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by dsimp only [expected]; rw [hN]; rfl)
  | succ r3 => cases r3 with
  | zero => exact hArm 22 0x8000000080008000 (hStepSw 22 (by rw [hBvEq 3 hN]; rfl)) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by dsimp only [expected]; rw [hN]; rfl)
  | succ r4 => cases r4 with
  | zero => exact hArm 21 0x000000000000808B (hStepSw 21 (by rw [hBvEq 4 hN]; rfl)) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by dsimp only [expected]; rw [hN]; rfl)
  | succ r5 => cases r5 with
  | zero => exact hArm 20 0x0000000080000001 (hStepSw 20 (by rw [hBvEq 5 hN]; rfl)) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by dsimp only [expected]; rw [hN]; rfl)
  | succ r6 => cases r6 with
  | zero => exact hArm 19 0x8000000080008081 (hStepSw 19 (by rw [hBvEq 6 hN]; rfl)) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by dsimp only [expected]; rw [hN]; rfl)
  | succ r7 => cases r7 with
  | zero => exact hArm 18 0x8000000000008009 (hStepSw 18 (by rw [hBvEq 7 hN]; rfl)) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by dsimp only [expected]; rw [hN]; rfl)
  | succ r8 => cases r8 with
  | zero => exact hArm 17 0x000000000000008A (hStepSw 17 (by rw [hBvEq 8 hN]; rfl)) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by dsimp only [expected]; rw [hN]; rfl)
  | succ r9 => cases r9 with
  | zero => exact hArm 16 0x0000000000000088 (hStepSw 16 (by rw [hBvEq 9 hN]; rfl)) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by dsimp only [expected]; rw [hN]; rfl)
  | succ r10 => cases r10 with
  | zero => exact hArm 15 0x0000000080008009 (hStepSw 15 (by rw [hBvEq 10 hN]; rfl)) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by dsimp only [expected]; rw [hN]; rfl)
  | succ r11 => cases r11 with
  | zero => exact hArm 14 0x000000008000000A (hStepSw 14 (by rw [hBvEq 11 hN]; rfl)) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by dsimp only [expected]; rw [hN]; rfl)
  | succ r12 => cases r12 with
  | zero => exact hArm 13 0x000000008000808B (hStepSw 13 (by rw [hBvEq 12 hN]; rfl)) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by dsimp only [expected]; rw [hN]; rfl)
  | succ r13 => cases r13 with
  | zero => exact hArm 12 0x800000000000008B (hStepSw 12 (by rw [hBvEq 13 hN]; rfl)) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by dsimp only [expected]; rw [hN]; rfl)
  | succ r14 => cases r14 with
  | zero => exact hArm 11 0x8000000000008089 (hStepSw 11 (by rw [hBvEq 14 hN]; rfl)) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by dsimp only [expected]; rw [hN]; rfl)
  | succ r15 => cases r15 with
  | zero => exact hArm 10 0x8000000000008003 (hStepSw 10 (by rw [hBvEq 15 hN]; rfl)) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by dsimp only [expected]; rw [hN]; rfl)
  | succ r16 => cases r16 with
  | zero => exact hArm 9 0x8000000000008002 (hStepSw 9 (by rw [hBvEq 16 hN]; rfl)) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by dsimp only [expected]; rw [hN]; rfl)
  | succ r17 => cases r17 with
  | zero => exact hArm 8 0x8000000000000080 (hStepSw 8 (by rw [hBvEq 17 hN]; rfl)) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by dsimp only [expected]; rw [hN]; rfl)
  | succ r18 => cases r18 with
  | zero => exact hArm 7 0x000000000000800A (hStepSw 7 (by rw [hBvEq 18 hN]; rfl)) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by dsimp only [expected]; rw [hN]; rfl)
  | succ r19 => cases r19 with
  | zero => exact hArm 6 0x800000008000000A (hStepSw 6 (by rw [hBvEq 19 hN]; rfl)) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by dsimp only [expected]; rw [hN]; rfl)
  | succ r20 => cases r20 with
  | zero => exact hArm 5 0x8000000080008081 (hStepSw 5 (by rw [hBvEq 20 hN]; rfl)) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by dsimp only [expected]; rw [hN]; rfl)
  | succ r21 => cases r21 with
  | zero => exact hArm 4 0x8000000000008080 (hStepSw 4 (by rw [hBvEq 21 hN]; rfl)) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by dsimp only [expected]; rw [hN]; rfl)
  | succ r22 => cases r22 with
  | zero => exact hArm 3 0x0000000080000001 (hStepSw 3 (by rw [hBvEq 22 hN]; rfl)) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by dsimp only [expected]; rw [hN]; rfl)
  | succ r23 => cases r23 with
  | zero => exact hArm 2 0x8000000080008008 (hStepSw 2 (by rw [hBvEq 23 hN]; rfl)) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl) (by dsimp only [expected]; rw [hN]; rfl)
  | succ r24 =>
    have hGe : 24 ≤ rBits.toNat := by omega
    exact hArm 1 0
      (hStepSw 1 (evalSwitchBranches_rc_ge24 hRLt hGe))
      (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl)
      (by unfold evalStepV2; dsimp only [activeFrameBody]; rw [hBody]; rfl)
      (by dsimp only [expected]; rw [listGetD_rc_ge24 hGe])

private theorem keccakRc_verified (q : Query) (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    ∃ round : ScalarVal,
      q.args = [.scalar round] ∧
      WellFormedV2 (entryProgForBody Captured.program 0) q ∧
      returnsExact Captured.program 0 q
        ⟨u64Val (listGetD specKeccakRC round.bits.toNat 0), q.callerMem⟩ := by
  have hArgTys : (Captured.body_0.locals.drop 1).take Captured.body_0.argumentCount = [tyUsize] := rfl
  have hMatch : checkArgsMatchV2 q.args [tyUsize] = true := by rw [← hArgTys]; exact hValid.2.1
  rcases q with ⟨args, cm⟩
  cases args with | nil => cases hMatch | cons a0 r1 =>
  have hP0 := (Bool.and_eq_true _ _).mp hMatch
  cases r1 with | cons _ _ => cases hP0.2 | nil =>
  let ⟨rBits, hEq, hRLt, _⟩ := checkValV2_uint_inv hP0.1
  subst hEq
  refine ⟨⟨.isize, false, rBits⟩, rfl, ?_⟩
  let ctx : BodyCtx := ⟨Captured.program, 0, Captured.body_0⟩
  have hInit := ctx.initStateV2_ok_frameV2 rfl keccakRc_admitted hValid rfl
  let base := entryMemoryWithCaller cm
  let expected := u64Val (listGetD specKeccakRC rBits.toNat 0)
  let ⟨_, hWp⟩ := keccakRc_wp_at_ret (p := entryProgForBody Captured.program 0) (cm := cm) (base := base) rfl hRLt
  have hRuns : RunsV2 (entryProgForBody Captured.program 0) (fun o => o = .returned ⟨expected, cm⟩)
      (stateV2 (frameV2 0 0 0 (initLocalsLoop Captured.body_0 [.scalar ⟨.isize, false, rBits⟩] 0 Captured.body_0.locals)) cm base) := by
    refine wpUntilV2_to_runsV2 ⟨_, wpUntilV2_mono (fun _ h => h) (fun _ h => False.elim h) (fun _ h => h) hWp⟩ ?_
    intro s ⟨ls, hS, hLs0, _⟩
    rw [hS]
    exact runsV2_done (evalStepV2_return_entry_any hValid.1 rfl rfl rfl rfl rfl rfl rfl hLs0 rfl rfl) rfl
  let ⟨_, hExec⟩ := execProgV2_of_runsV2 hInit hRuns
  let ⟨hWf, hBeh, hNdiv, hPost⟩ := spec_and_behaviorV2_of_exec_eq hExec
  exact ⟨hWf, hNdiv, hBeh, hPost _ rfl⟩

private theorem keccakRc_callee_returns {p : Program} {dst : Place} {t : BasicBlockId}
    {stack : List FrameState} {cm : CallerMemory} {base : MemoryState} {rBits : BitVec 128}
    (hBody : Trusted.MirSemantics.getElem? p.bodies 0 = some Captured.body_0)
    (hRLt : rBits.toNat < Nat.pow 2 64) :
    let expected := u64Val (listGetD specKeccakRC rBits.toNat 0)
    ∃ fuel, wpUntilV2 p
      (CalleeReturnsV2 p 0 dst t stack cm (fun r memD => r = expected ∧ memD = base))
      (fun _ => False) (fun _ => False) fuel
      (mkStateV2 (calleeFrameV2 0
        (initLocalsLoop Captured.body_0 [.scalar ⟨.isize, false, rBits⟩] 0 Captured.body_0.locals)
        dst t :: stack) cm base) := by
  intro expected
  let ⟨fuel, hWp⟩ := keccakRc_wp_at_ret (p := p) (cm := cm) (base := base) hBody hRLt
  have hLift := wpReachV2_lift_callee (dst := dst) (t := t) (stack := stack) hBody keccakRc_clean_leaf rfl rfl hWp
  refine ⟨fuel, wpUntilV2_mono ?_ (fun _ h => h) (fun _ h => h) hLift⟩
  intro s ⟨frEnd, mEnd, hS, _, _, ls, hFr, hLs0, hDealloc⟩
  cases hFr; rw [hS]
  refine ⟨setRetMeta (some dst) (some t) (frameV2 0 26 0 ls), Captured.body_0,
    _, tyU64, expected, base,
    rfl, rfl, rfl, rfl, ?_, hBody, rfl, rfl, rfl, rfl, rfl, rfl, hLs0, hDealloc, rfl, rfl, rfl, rfl⟩
  unfold activeFrameBody; exact hBody

/-! ## Shared State Extraction & Symbolic Helpers for `body_1..body_3` -/

private theorem checkValV2_u64Array_inv {n : Nat} {v : Val}
    (h : checkValV2 v (.array tyU64 n) = true) :
    ∃ ws : List UInt64, ws.length = n ∧ v = stateVal ws := by
  cases v with
  | array vs =>
    rw [checkValV2_array_eq] at h
    have hP := (Bool.and_eq_true _ _).mp h
    have hLen : vs.length = n := Nat.eq_of_beq_eq_true hP.1
    have hRec : ∀ xs : List Val, checkValUniformV2 (fun x => checkValV2 x tyU64) xs = true →
        ∃ ws : List UInt64, ws.length = xs.length ∧ xs = ws.map u64Val := by
      intro xs
      induction xs with
      | nil => intro _; exact ⟨[], rfl, rfl⟩
      | cons x xr ih =>
        intro hx
        have hp := (Bool.and_eq_true _ _).mp hx
        let ⟨bits, hEq, hLt, _⟩ := checkValV2_uint_inv hp.1
        let ⟨ws, hWL, hWMap⟩ := ih hp.2
        let w : UInt64 := UInt64.ofNat bits.toNat
        have hWVal : x = u64Val w := by
          rw [hEq]; dsimp only [u64Val]
          apply congrArg Val.scalar; apply congrArg (ScalarVal.mk .i64 false)
          apply bitVec_eq_of_toNat_eq
          have hWToNat : w.toNat = bits.toNat := by
            change bits.toNat % Nat.pow 2 64 = bits.toNat
            exact Nat.mod_eq_of_lt hLt
          rw [hWToNat, bv_toNat_ofNat_of_lt (Nat.lt_trans hLt (by decide))]
        exact ⟨w :: ws, by dsimp only [List.length]; rw [hWL], by dsimp only [List.map]; rw [hWVal, hWMap]⟩
    let ⟨ws, hWL, hWMap⟩ := hRec vs hP.2
    exact ⟨ws, by rw [hWL, hLen], by dsimp only [stateVal]; rw [hWMap]⟩
  | boxPtr _ ov => cases ov <;> cases h
  | optionVal ov => cases ov <;> cases h
  | _ => cases h

private abbrev stateArgTys : List MirTy := [.array tyU64 25]
private abbrev chiIotaArgTys : List MirTy := [.array tyU64 25, tyU64]

private abbrev sLane (k : Nat) : SymValV2 := .projIndex 25 k (.arg 0)

private abbrev rotSv (sv : SymValV2) (r : Nat) : SymValV2 :=
  .binOp .bitOr
    (.binOp .shl sv (.conc (.scalar ⟨.i32, true, BitVec.ofNat 128 r⟩)))
    (.binOp .shr sv (.conc (.scalar ⟨.i32, true, BitVec.ofNat 128 (64 - r)⟩)))

/-! ## Body 1: `keccak::keccak_theta` -/

private abbrev thetaC (x : Nat) : SymValV2 :=
  .binOp .bitXor (.binOp .bitXor (.binOp .bitXor (.binOp .bitXor
    (sLane x) (sLane (x + 5))) (sLane (x + 10))) (sLane (x + 15))) (sLane (x + 20))

private abbrev thetaD (x : Nat) : SymValV2 :=
  .binOp .bitXor (thetaC ((x + 4) % 5)) (rotSv (thetaC ((x + 1) % 5)) 1)

private abbrev thetaRetElems : List SymValV2 :=
  (List.range 25).map fun i => .binOp .bitXor (sLane i) (thetaD (i % 5))

private abbrev thetaRetSv : SymValV2 := .array thetaRetElems
private abbrev thetaRetCuts : SymCutConfigV2 := ⟨[], [], [(0, 542)]⟩

set_option maxRecDepth 4096 in
private theorem theta_admitted :
    BodyStaticAdmittedV2 Captured.program Captured.body_1 = true := rfl

set_option maxRecDepth 4096 in
private theorem theta_clean_leaf :
    bodyIsCleanLeafV2 Captured.body_1 = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem theta_cut_summary :
    symCutSummary (symObsCheckValOnly stateArgTys)
      (symExecTreeV2 Captured.body_1 thetaRetCuts 550 (initSymFrameV2 1 Captured.body_1) []) =
      some (0, 1, 0, 542, true, true,
        .val thetaRetSv :: .val (.arg 0) :: List.replicate 180 .dead) := rfl

private theorem theta_ret_eval {base : MemoryState} {s : List UInt64} (hLen : s.length = 25) :
    thetaRetSv.evalFrom [stateVal s] base = some (stateVal (specKeccakTheta s)) := by
  have hArg : (SymValV2.arg 0).evalFrom [stateVal s] base = some (stateVal s) := by
    rw [SymValV2.evalFrom_arg]; rfl
  let lane : Nat → UInt64 := fun i => listGetD s i 0
  let cVal : Nat → UInt64 := fun x =>
    lane x ^^^ lane (x + 5) ^^^ lane (x + 10) ^^^ lane (x + 15) ^^^ lane (x + 20)
  have hLane : ∀ k, k < 25 → (sLane k).evalFrom [stateVal s] base = some (u64Val (lane k)) :=
    fun k hk => eval_projIndex_stateVal hArg hLen hk
  have hC : ∀ x, x < 5 → (thetaC x).evalFrom [stateVal s] base = some (u64Val (cVal x)) := by
    intro x hx
    exact eval_u64_xor (eval_u64_xor (eval_u64_xor (eval_u64_xor
      (hLane x (by omega)) (hLane (x + 5) (by omega))) (hLane (x + 10) (by omega)))
      (hLane (x + 15) (by omega))) (hLane (x + 20) (by omega))
  have hElem : ∀ i, i < 25 →
      (SymValV2.binOp .bitXor (sLane i) (thetaD (i % 5))).evalFrom [stateVal s] base =
        some (u64Val (lane i ^^^ cVal ((i + 4) % 5) ^^^ specRot64 (cVal ((i + 1) % 5)) 1)) := by
    intro i hi
    have hMod4 : (i % 5 + 4) % 5 = (i + 4) % 5 := by omega
    have hMod1 : (i % 5 + 1) % 5 = (i + 1) % 5 := by omega
    have hD : (thetaD (i % 5)).evalFrom [stateVal s] base =
        some (u64Val (cVal ((i + 4) % 5) ^^^ specRot64 (cVal ((i + 1) % 5)) 1)) := by
      dsimp only [thetaD]; rw [hMod4, hMod1]
      exact eval_u64_xor (hC _ (by omega)) (eval_u64_rotl (hC _ (by omega)) (by decide) (by decide))
    have hX := eval_u64_xor (hLane i hi) hD
    rw [← u64_xor_assoc] at hX
    exact hX
  have hCList : ∀ k, k < 5 → listGetD ((List.range 5).map cVal) k 0 = cVal k := by
    intro k hk
    cases k with | zero => rfl | succ k =>
    cases k with | zero => rfl | succ k =>
    cases k with | zero => rfl | succ k =>
    cases k with | zero => rfl | succ k =>
    cases k with | zero => rfl | succ k => omega
  have hCons := evalSymValsV2From_cons [stateVal s] base
  rw [SymValV2.evalFrom_array]
  dsimp only [thetaRetElems, specKeccakTheta, List.range, List.range.loop, List.map, listGetD]
  have hEv : ∀ i, i < 25 → (SymValV2.binOp .bitXor (sLane i) (thetaD (i % 5))).evalFrom [stateVal s] base =
      some (u64Val (lane i ^^^ cVal ((i + 4) % 5) ^^^ specRot64 (cVal ((i + 1) % 5)) 1)) := hElem
  have hNil : evalSymValsV2From [stateVal s] base [] = some [] := rfl
  have hAll :=
    hCons _ _ _ _ (hEv 0 (by decide)) (hCons _ _ _ _ (hEv 1 (by decide))
    (hCons _ _ _ _ (hEv 2 (by decide)) (hCons _ _ _ _ (hEv 3 (by decide))
    (hCons _ _ _ _ (hEv 4 (by decide)) (hCons _ _ _ _ (hEv 5 (by decide))
    (hCons _ _ _ _ (hEv 6 (by decide)) (hCons _ _ _ _ (hEv 7 (by decide))
    (hCons _ _ _ _ (hEv 8 (by decide)) (hCons _ _ _ _ (hEv 9 (by decide))
    (hCons _ _ _ _ (hEv 10 (by decide)) (hCons _ _ _ _ (hEv 11 (by decide))
    (hCons _ _ _ _ (hEv 12 (by decide)) (hCons _ _ _ _ (hEv 13 (by decide))
    (hCons _ _ _ _ (hEv 14 (by decide)) (hCons _ _ _ _ (hEv 15 (by decide))
    (hCons _ _ _ _ (hEv 16 (by decide)) (hCons _ _ _ _ (hEv 17 (by decide))
    (hCons _ _ _ _ (hEv 18 (by decide)) (hCons _ _ _ _ (hEv 19 (by decide))
    (hCons _ _ _ _ (hEv 20 (by decide)) (hCons _ _ _ _ (hEv 21 (by decide))
    (hCons _ _ _ _ (hEv 22 (by decide)) (hCons _ _ _ _ (hEv 23 (by decide))
    (hCons _ _ _ _ (hEv 24 (by decide)) hNil))))))))))))))))))))))))
  rw [hAll]; rfl

set_option maxRecDepth 4096 in
private theorem theta_wp_at_ret {p : Program} {cm : CallerMemory} {base : MemoryState}
    {s : List UInt64}
    (hBody : Trusted.MirSemantics.getElem? p.bodies 1 = some Captured.body_1)
    (hCM : validCallerMemory cm = true)
    (hBaseScope : memInCallerScope cm base)
    (hLen : s.length = 25) :
    let args : List Val := [stateVal s]
    let expected := stateVal (specKeccakTheta s)
    ∃ fuel, wpReachV2 p
      (fun st => ∃ ls, st = stateV2 (frameV2 1 0 542 ls) cm base ∧
        Trusted.MirSemantics.getElem? ls 0 = some (.immediate (some expected)) ∧
        deallocateFrameLocalsV2 base ls = .ok base)
      fuel
      (stateV2 (frameV2 1 0 0 (initLocalsLoop Captured.body_1 args 0 Captured.body_1.locals)) cm base) := by
  intro args expected
  have hChkS : checkValV2 (stateVal s) (.array tyU64 25) = true := by
    have hC := checkValV2_stateVal s; rw [hLen] at hC; exact hC
  have hMatch : checkArgsMatchV2 args stateArgTys = true := by
    dsimp only [args, stateArgTys, checkArgsMatchV2]; rw [hChkS]; rfl
  have hArgLen : ∀ k, k < Captured.body_1.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? args k = some v := by
    intro k hk; cases k with | zero => exact ⟨_, rfl⟩ | succ k1 =>
    exact False.elim (Nat.not_lt_zero k1 (Nat.lt_of_succ_lt_succ hk))
  let stopP : State → Prop := fun st =>
    ∃ ls, st = stateV2 (frameV2 1 0 542 ls) cm base ∧
      Trusted.MirSemantics.getElem? ls 0 = some (.immediate (some expected)) ∧
      deallocateFrameLocalsV2 base ls = .ok base
  let onCB : BasicBlockId → FrameState → MemoryState → Prop := fun _ fr ms => stopP (stateV2 fr cm ms)
  let ⟨fr, obs, hTree, hDef, hBlk, hSt, hMem, hObs, hLocs⟩ := symCutSummary_sound theta_cut_summary
  have hConc0 := initSymFrameV2_concretizeFrom (defId := 1) (body := Captured.body_1) (base := base) hArgLen
  refine symExecTreeV2WithTrees_wpUntilOkV2 (p := p) (body := Captured.body_1)
    (q := ⟨args, cm⟩) (base := base) (cuts := thetaRetCuts) (stop := stopP)
    (post := fun _ => False) (onCutBlock := onCB) (onCutCall := fun _ _ _ _ _ _ => False)
    hCM hBaseScope
    (fun _ fr ms h => ⟨0, wpUntilV2_stop h⟩) (fun _ _ _ _ _ _ h => False.elim h)
    hBody rfl (initSymFrameV2_locals_wf 1 Captured.body_1) hConc0 hTree ?_
  have hRet := theta_ret_eval (base := base) hLen
  have hSl0 : (SymSlotV2.val thetaRetSv).concretizeFrom args base = some (.immediate (some expected)) := by
    dsimp only [SymSlotV2.concretizeFrom]; rw [hRet]
  have hSl1 : (SymSlotV2.val (.arg 0)).concretizeFrom args base = some (.immediate (some (stateVal s))) := by
    dsimp only [SymSlotV2.concretizeFrom]; rw [SymValV2.evalFrom_arg]; rfl
  have hConcEnd : concretizeLocalsV2From args base fr.locals =
      some (.immediate (some expected) :: .immediate (some (stateVal s)) :: List.replicate 180 .dead) := by
    unfold concretizeLocalsV2From
    rw [binTreeToListMapOpt_eq_listMapOpt, hLocs]
    exact listMapOpt_symSlot_cons _ _ _ _ hSl0
      (listMapOpt_symSlot_cons _ _ _ _ hSl1
        (listMapOpt_symSlot_replicate_dead args base 180))
  refine ⟨symObsCheckValOnly_sound hMatch hObs,
          base, frameV2 1 0 542 (.immediate (some expected) :: .immediate (some (stateVal s)) :: List.replicate 180 .dead),
          ?_, ?_, _, rfl, rfl, deallocateFrameLocalsV2_of_concretize hConcEnd⟩
  · rw [hMem]; rfl
  · dsimp only [SymFrameV2.concretizeFrom]; rw [hConcEnd, hDef, hBlk, hSt]

set_option maxRecDepth 4096 in
private theorem theta_verified (q : Query) (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    ∃ s : List UInt64,
      q.args = [stateVal s] ∧ s.length = 25 ∧
      WellFormedV2 (entryProgForBody Captured.program 1) q ∧
      returnsExact Captured.program 1 q ⟨stateVal (specKeccakTheta s), q.callerMem⟩ := by
  have hArgTys : (Captured.body_1.locals.drop 1).take Captured.body_1.argumentCount = stateArgTys := rfl
  have hMatch : checkArgsMatchV2 q.args stateArgTys = true := by rw [← hArgTys]; exact hValid.2.1
  rcases q with ⟨args, cm⟩
  cases args with | nil => cases hMatch | cons a0 r1 =>
  have hP0 := (Bool.and_eq_true _ _).mp hMatch
  cases r1 with | cons _ _ => cases hP0.2 | nil =>
  let ⟨s, hLen, hEqS⟩ := checkValV2_u64Array_inv hP0.1
  subst hEqS
  refine ⟨s, rfl, hLen, ?_⟩
  let ctx : BodyCtx := ⟨Captured.program, 1, Captured.body_1⟩
  have hInit := ctx.initStateV2_ok_frameV2 rfl theta_admitted hValid rfl
  let base := entryMemoryWithCaller cm
  let expected := stateVal (specKeccakTheta s)
  let ⟨_, hWp⟩ := theta_wp_at_ret (p := entryProgForBody Captured.program 1) (cm := cm) (base := base)
    rfl hValid.1 (memInCallerScope_entry cm) hLen
  have hRuns : RunsV2 (entryProgForBody Captured.program 1) (fun o => o = .returned ⟨expected, cm⟩)
      (stateV2 (frameV2 1 0 0 (initLocalsLoop Captured.body_1 [stateVal s] 0 Captured.body_1.locals)) cm base) := by
    refine wpUntilV2_to_runsV2 ⟨_, wpUntilV2_mono (fun _ h => h) (fun _ h => False.elim h) (fun _ h => h) hWp⟩ ?_
    intro st ⟨ls, hS, hLs0, _⟩
    rw [hS]
    have hR : refsValidInMem base (.array tyU64 25) expected = true := refsValidInMem_stateVal base (specKeccakTheta s)
    have hSp : valueAccessSpans base (.array tyU64 25) expected = [] := valueAccessSpans_stateVal base (specKeccakTheta s)
    exact runsV2_done (evalStepV2_return_entry_any hValid.1 rfl rfl rfl rfl rfl rfl rfl hLs0 hR (by rw [hSp]; rfl)) rfl
  let ⟨_, hExec⟩ := execProgV2_of_runsV2 hInit hRuns
  let ⟨hWf, hBeh, hNdiv, hPost⟩ := spec_and_behaviorV2_of_exec_eq hExec
  exact ⟨hWf, hNdiv, hBeh, hPost _ rfl⟩

set_option maxRecDepth 4096 in
private theorem theta_callee_returns {p : Program} {dst : Place} {t : BasicBlockId}
    {stack : List FrameState} {cm : CallerMemory} {base : MemoryState} {s : List UInt64}
    (hBody : Trusted.MirSemantics.getElem? p.bodies 1 = some Captured.body_1)
    (hCM : validCallerMemory cm = true)
    (hBaseScope : memInCallerScope cm base)
    (hLen : s.length = 25) :
    let expected := stateVal (specKeccakTheta s)
    ∃ fuel, wpUntilV2 p
      (CalleeReturnsV2 p 1 dst t stack cm (fun r memD => r = expected ∧ memD = base))
      (fun _ => False) (fun _ => False) fuel
      (mkStateV2 (calleeFrameV2 1
        (initLocalsLoop Captured.body_1 [stateVal s] 0 Captured.body_1.locals) dst t :: stack) cm base) := by
  intro expected
  let ⟨fuel, hWp⟩ := theta_wp_at_ret (p := p) (cm := cm) (base := base) hBody hCM hBaseScope hLen
  have hLift := wpReachV2_lift_callee (dst := dst) (t := t) (stack := stack) hBody theta_clean_leaf rfl rfl hWp
  refine ⟨fuel, wpUntilV2_mono ?_ (fun _ h => h) (fun _ h => h) hLift⟩
  intro st ⟨frEnd, mEnd, hS, _, _, ls, hFr, hLs0, hDealloc⟩
  cases hFr; rw [hS]
  have hR : refsValidInMem base (.array tyU64 25) expected = true := refsValidInMem_stateVal base (specKeccakTheta s)
  have hSp : valueAccessSpans base (.array tyU64 25) expected = [] := valueAccessSpans_stateVal base (specKeccakTheta s)
  refine ⟨setRetMeta (some dst) (some t) (frameV2 1 0 542 ls), Captured.body_1,
    _, .array tyU64 25, expected, base,
    rfl, rfl, rfl, rfl, ?_, hBody, rfl, rfl, rfl, rfl, rfl, rfl, hLs0, hDealloc, hR, ?_, rfl, rfl⟩
  · unfold activeFrameBody; exact hBody
  · change spansPairwiseDisjoint (valueAccessSpans base (.array tyU64 25) expected) = true; rw [hSp]; rfl

/-! ## Body 2: `keccak::keccak_rho_pi` -/

private abbrev rhoPiRetElems : List SymValV2 :=
  [ sLane 0,
    rotSv (sLane 6) 44,  rotSv (sLane 12) 43, rotSv (sLane 18) 21, rotSv (sLane 24) 14,
    rotSv (sLane 3) 28,  rotSv (sLane 9) 20,  rotSv (sLane 10) 3,  rotSv (sLane 16) 45, rotSv (sLane 22) 61,
    rotSv (sLane 1) 1,   rotSv (sLane 7) 6,   rotSv (sLane 13) 25, rotSv (sLane 19) 8,  rotSv (sLane 20) 18,
    rotSv (sLane 4) 27,  rotSv (sLane 5) 36,  rotSv (sLane 11) 10, rotSv (sLane 17) 15, rotSv (sLane 23) 56,
    rotSv (sLane 2) 62,  rotSv (sLane 8) 55,  rotSv (sLane 14) 39, rotSv (sLane 15) 41, rotSv (sLane 21) 2 ]

private abbrev rhoPiRetSv : SymValV2 := .array rhoPiRetElems
private abbrev rhoPiRetCuts : SymCutConfigV2 := ⟨[], [], [(0, 440)]⟩

set_option maxRecDepth 4096 in
private theorem rhoPi_admitted :
    BodyStaticAdmittedV2 Captured.program Captured.body_2 = true := rfl

set_option maxRecDepth 4096 in
private theorem rhoPi_clean_leaf :
    bodyIsCleanLeafV2 Captured.body_2 = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem rhoPi_cut_summary :
    symCutSummary (symObsCheckValOnly stateArgTys)
      (symExecTreeV2 Captured.body_2 rhoPiRetCuts 450 (initSymFrameV2 2 Captured.body_2) []) =
      some (0, 2, 0, 440, true, true,
        .val rhoPiRetSv :: .val (.arg 0) :: List.replicate 146 .dead) := rfl

private theorem refs_stateVal_if (m : MemoryState) (ws : List UInt64) (hLen : ws.length = 25) :
    (if !tyHasDynV2 (.array tyU64 25) then refsValidInMem m (.array tyU64 25) (stateVal ws)
     else refsValidInMemWithVTables [] m (.array tyU64 25) (stateVal ws)) = true := by
  have hR := refsValidInMem_stateVal m ws; rw [hLen] at hR; exact hR

private theorem spans_stateVal_if (m : MemoryState) (ws : List UInt64) (hLen : ws.length = 25) :
    spansPairwiseDisjoint
      (if !tyHasDynV2 (.array tyU64 25) then valueAccessSpans m (.array tyU64 25) (stateVal ws)
       else valueAccessSpansWithVTables [] m (.array tyU64 25) (stateVal ws)) = true := by
  have hSp : valueAccessSpans m (.array tyU64 25) (stateVal ws) = [] := by
    have h := valueAccessSpans_stateVal m ws; rw [hLen] at h; exact h
  change spansPairwiseDisjoint (valueAccessSpans m (.array tyU64 25) (stateVal ws)) = true
  rw [hSp]; rfl

private theorem specKeccakRhoPi_gen (f : Nat → UInt64) :
    (List.range 25).foldl (fun b i => Spec.Model.listSet b (specKeccakPi i) (f i)) (List.replicate 25 0) =
      [f 0, f 6, f 12, f 18, f 24, f 3, f 9, f 10, f 16, f 22, f 1, f 7, f 13, f 19, f 20,
       f 4, f 5, f 11, f 17, f 23, f 2, f 8, f 14, f 15, f 21] := by
  have hRange : List.range 25 =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] := by decide
  have hRep : List.replicate 25 (0 : UInt64) =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide
  have hStep : ∀ (i p : Nat) (xs : List UInt64) (rest : List Nat), specKeccakPi i = p →
      (i :: rest).foldl (fun b j => Spec.Model.listSet b (specKeccakPi j) (f j)) xs =
      rest.foldl (fun b j => Spec.Model.listSet b (specKeccakPi j) (f j)) (Spec.Model.listSet xs p (f i)) := by
    intro i p xs rest hp; dsimp only [List.foldl]; rw [hp]
  rw [hRange, hRep]
  rw [hStep 0 0 _ _ (by decide)]; dsimp only [Spec.Model.listSet]
  rw [hStep 1 10 _ _ (by decide)]; dsimp only [Spec.Model.listSet]
  rw [hStep 2 20 _ _ (by decide)]; dsimp only [Spec.Model.listSet]
  rw [hStep 3 5 _ _ (by decide)]; dsimp only [Spec.Model.listSet]
  rw [hStep 4 15 _ _ (by decide)]; dsimp only [Spec.Model.listSet]
  rw [hStep 5 16 _ _ (by decide)]; dsimp only [Spec.Model.listSet]
  rw [hStep 6 1 _ _ (by decide)]; dsimp only [Spec.Model.listSet]
  rw [hStep 7 11 _ _ (by decide)]; dsimp only [Spec.Model.listSet]
  rw [hStep 8 21 _ _ (by decide)]; dsimp only [Spec.Model.listSet]
  rw [hStep 9 6 _ _ (by decide)]; dsimp only [Spec.Model.listSet]
  rw [hStep 10 7 _ _ (by decide)]; dsimp only [Spec.Model.listSet]
  rw [hStep 11 17 _ _ (by decide)]; dsimp only [Spec.Model.listSet]
  rw [hStep 12 2 _ _ (by decide)]; dsimp only [Spec.Model.listSet]
  rw [hStep 13 12 _ _ (by decide)]; dsimp only [Spec.Model.listSet]
  rw [hStep 14 22 _ _ (by decide)]; dsimp only [Spec.Model.listSet]
  rw [hStep 15 23 _ _ (by decide)]; dsimp only [Spec.Model.listSet]
  rw [hStep 16 8 _ _ (by decide)]; dsimp only [Spec.Model.listSet]
  rw [hStep 17 18 _ _ (by decide)]; dsimp only [Spec.Model.listSet]
  rw [hStep 18 3 _ _ (by decide)]; dsimp only [Spec.Model.listSet]
  rw [hStep 19 13 _ _ (by decide)]; dsimp only [Spec.Model.listSet]
  rw [hStep 20 14 _ _ (by decide)]; dsimp only [Spec.Model.listSet]
  rw [hStep 21 24 _ _ (by decide)]; dsimp only [Spec.Model.listSet]
  rw [hStep 22 9 _ _ (by decide)]; dsimp only [Spec.Model.listSet]
  rw [hStep 23 19 _ _ (by decide)]; dsimp only [Spec.Model.listSet]
  rw [hStep 24 4 _ _ (by decide)]; dsimp only [Spec.Model.listSet]
  rfl

private theorem rhoPi_ret_eval {base : MemoryState} {s : List UInt64} (hLen : s.length = 25) :
    rhoPiRetSv.evalFrom [stateVal s] base = some (stateVal (specKeccakRhoPi s)) := by
  have hArg : (SymValV2.arg 0).evalFrom [stateVal s] base = some (stateVal s) := by
    rw [SymValV2.evalFrom_arg]; rfl
  have hL : ∀ k, k < 25 → (sLane k).evalFrom [stateVal s] base = some (u64Val (listGetD s k 0)) :=
    fun k hk => eval_projIndex_stateVal hArg hLen hk
  have hR : ∀ k r, k < 25 → 0 < r → r < 64 →
      (rotSv (sLane k) r).evalFrom [stateVal s] base = some (u64Val (specRot64 (listGetD s k 0) r)) :=
    fun k r hk hp hl => eval_u64_rotl (hL k hk) hp hl
  have hCons := evalSymValsV2From_cons [stateVal s] base
  rw [SymValV2.evalFrom_array]
  have hNil : evalSymValsV2From [stateVal s] base [] = some [] := rfl
  have hAll :=
    hCons _ _ _ _ (hL 0 (by decide))
    (hCons _ _ _ _ (hR 6 44 (by decide) (by decide) (by decide))
    (hCons _ _ _ _ (hR 12 43 (by decide) (by decide) (by decide))
    (hCons _ _ _ _ (hR 18 21 (by decide) (by decide) (by decide))
    (hCons _ _ _ _ (hR 24 14 (by decide) (by decide) (by decide))
    (hCons _ _ _ _ (hR 3 28 (by decide) (by decide) (by decide))
    (hCons _ _ _ _ (hR 9 20 (by decide) (by decide) (by decide))
    (hCons _ _ _ _ (hR 10 3 (by decide) (by decide) (by decide))
    (hCons _ _ _ _ (hR 16 45 (by decide) (by decide) (by decide))
    (hCons _ _ _ _ (hR 22 61 (by decide) (by decide) (by decide))
    (hCons _ _ _ _ (hR 1 1 (by decide) (by decide) (by decide))
    (hCons _ _ _ _ (hR 7 6 (by decide) (by decide) (by decide))
    (hCons _ _ _ _ (hR 13 25 (by decide) (by decide) (by decide))
    (hCons _ _ _ _ (hR 19 8 (by decide) (by decide) (by decide))
    (hCons _ _ _ _ (hR 20 18 (by decide) (by decide) (by decide))
    (hCons _ _ _ _ (hR 4 27 (by decide) (by decide) (by decide))
    (hCons _ _ _ _ (hR 5 36 (by decide) (by decide) (by decide))
    (hCons _ _ _ _ (hR 11 10 (by decide) (by decide) (by decide))
    (hCons _ _ _ _ (hR 17 15 (by decide) (by decide) (by decide))
    (hCons _ _ _ _ (hR 23 56 (by decide) (by decide) (by decide))
    (hCons _ _ _ _ (hR 2 62 (by decide) (by decide) (by decide))
    (hCons _ _ _ _ (hR 8 55 (by decide) (by decide) (by decide))
    (hCons _ _ _ _ (hR 14 39 (by decide) (by decide) (by decide))
    (hCons _ _ _ _ (hR 15 41 (by decide) (by decide) (by decide))
    (hCons _ _ _ _ (hR 21 2 (by decide) (by decide) (by decide)) hNil))))))))))))))))))))))))
  have hSpec : specKeccakRhoPi s =
      [listGetD s 0 0, specRot64 (listGetD s 6 0) 44, specRot64 (listGetD s 12 0) 43,
       specRot64 (listGetD s 18 0) 21, specRot64 (listGetD s 24 0) 14,
       specRot64 (listGetD s 3 0) 28, specRot64 (listGetD s 9 0) 20,
       specRot64 (listGetD s 10 0) 3, specRot64 (listGetD s 16 0) 45,
       specRot64 (listGetD s 22 0) 61, specRot64 (listGetD s 1 0) 1,
       specRot64 (listGetD s 7 0) 6, specRot64 (listGetD s 13 0) 25,
       specRot64 (listGetD s 19 0) 8, specRot64 (listGetD s 20 0) 18,
       specRot64 (listGetD s 4 0) 27, specRot64 (listGetD s 5 0) 36,
       specRot64 (listGetD s 11 0) 10, specRot64 (listGetD s 17 0) 15,
       specRot64 (listGetD s 23 0) 56, specRot64 (listGetD s 2 0) 62,
       specRot64 (listGetD s 8 0) 55, specRot64 (listGetD s 14 0) 39,
       specRot64 (listGetD s 15 0) 41, specRot64 (listGetD s 21 0) 2] :=
    specKeccakRhoPi_gen (fun i => specRot64 (listGetD s i 0) (listGetD specKeccakRho i 0))
  rw [hAll, hSpec]; rfl

set_option maxRecDepth 4096 in
private theorem rhoPi_wp_at_ret {p : Program} {cm : CallerMemory} {base : MemoryState}
    {s : List UInt64}
    (hBody : Trusted.MirSemantics.getElem? p.bodies 2 = some Captured.body_2)
    (hCM : validCallerMemory cm = true)
    (hBaseScope : memInCallerScope cm base)
    (hLen : s.length = 25) :
    let args : List Val := [stateVal s]
    let expected := stateVal (specKeccakRhoPi s)
    ∃ fuel, wpReachV2 p
      (fun st => ∃ ls, st = stateV2 (frameV2 2 0 440 ls) cm base ∧
        Trusted.MirSemantics.getElem? ls 0 = some (.immediate (some expected)) ∧
        deallocateFrameLocalsV2 base ls = .ok base)
      fuel
      (stateV2 (frameV2 2 0 0 (initLocalsLoop Captured.body_2 args 0 Captured.body_2.locals)) cm base) := by
  intro args expected
  have hChkS : checkValV2 (stateVal s) (.array tyU64 25) = true := by
    have hC := checkValV2_stateVal s; rw [hLen] at hC; exact hC
  have hMatch : checkArgsMatchV2 args stateArgTys = true := by
    dsimp only [args, stateArgTys, checkArgsMatchV2]; rw [hChkS]; rfl
  have hArgLen : ∀ k, k < Captured.body_2.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? args k = some v := by
    intro k hk; cases k with | zero => exact ⟨_, rfl⟩ | succ k1 =>
    exact False.elim (Nat.not_lt_zero k1 (Nat.lt_of_succ_lt_succ hk))
  let stopP : State → Prop := fun st =>
    ∃ ls, st = stateV2 (frameV2 2 0 440 ls) cm base ∧
      Trusted.MirSemantics.getElem? ls 0 = some (.immediate (some expected)) ∧
      deallocateFrameLocalsV2 base ls = .ok base
  let onCB : BasicBlockId → FrameState → MemoryState → Prop := fun _ fr ms => stopP (stateV2 fr cm ms)
  let ⟨fr, obs, hTree, hDef, hBlk, hSt, hMem, hObs, hLocs⟩ := symCutSummary_sound rhoPi_cut_summary
  have hConc0 := initSymFrameV2_concretizeFrom (defId := 2) (body := Captured.body_2) (base := base) hArgLen
  refine symExecTreeV2WithTrees_wpUntilOkV2 (p := p) (body := Captured.body_2)
    (q := ⟨args, cm⟩) (base := base) (cuts := rhoPiRetCuts) (stop := stopP)
    (post := fun _ => False) (onCutBlock := onCB) (onCutCall := fun _ _ _ _ _ _ => False)
    hCM hBaseScope
    (fun _ fr ms h => ⟨0, wpUntilV2_stop h⟩) (fun _ _ _ _ _ _ h => False.elim h)
    hBody rfl (initSymFrameV2_locals_wf 2 Captured.body_2) hConc0 hTree ?_
  have hRet := rhoPi_ret_eval (base := base) hLen
  have hSl0 : (SymSlotV2.val rhoPiRetSv).concretizeFrom args base = some (.immediate (some expected)) := by
    dsimp only [SymSlotV2.concretizeFrom]; rw [hRet]
  have hSl1 : (SymSlotV2.val (.arg 0)).concretizeFrom args base = some (.immediate (some (stateVal s))) := by
    dsimp only [SymSlotV2.concretizeFrom]; rw [SymValV2.evalFrom_arg]; rfl
  have hConcEnd : concretizeLocalsV2From args base fr.locals =
      some (.immediate (some expected) :: .immediate (some (stateVal s)) :: List.replicate 146 .dead) := by
    unfold concretizeLocalsV2From
    rw [binTreeToListMapOpt_eq_listMapOpt, hLocs]
    exact listMapOpt_symSlot_cons _ _ _ _ hSl0
      (listMapOpt_symSlot_cons _ _ _ _ hSl1
        (listMapOpt_symSlot_replicate_dead args base 146))
  refine ⟨symObsCheckValOnly_sound hMatch hObs,
          base, frameV2 2 0 440 (.immediate (some expected) :: .immediate (some (stateVal s)) :: List.replicate 146 .dead),
          ?_, ?_, _, rfl, rfl, deallocateFrameLocalsV2_of_concretize hConcEnd⟩
  · rw [hMem]; rfl
  · dsimp only [SymFrameV2.concretizeFrom]; rw [hConcEnd, hDef, hBlk, hSt]

set_option maxRecDepth 4096 in
private theorem rhoPi_verified (q : Query) (hValid : ValidEntryArgsV2 Captured.body_2 q) :
    ∃ s : List UInt64,
      q.args = [stateVal s] ∧ s.length = 25 ∧
      WellFormedV2 (entryProgForBody Captured.program 2) q ∧
      returnsExact Captured.program 2 q ⟨stateVal (specKeccakRhoPi s), q.callerMem⟩ := by
  have hArgTys : (Captured.body_2.locals.drop 1).take Captured.body_2.argumentCount = stateArgTys := rfl
  have hMatch : checkArgsMatchV2 q.args stateArgTys = true := by rw [← hArgTys]; exact hValid.2.1
  rcases q with ⟨args, cm⟩
  cases args with | nil => cases hMatch | cons a0 r1 =>
  have hP0 := (Bool.and_eq_true _ _).mp hMatch
  cases r1 with | cons _ _ => cases hP0.2 | nil =>
  let ⟨s, hLen, hEqS⟩ := checkValV2_u64Array_inv hP0.1
  subst hEqS
  refine ⟨s, rfl, hLen, ?_⟩
  let ctx : BodyCtx := ⟨Captured.program, 2, Captured.body_2⟩
  have hInit := ctx.initStateV2_ok_frameV2 rfl rhoPi_admitted hValid rfl
  let base := entryMemoryWithCaller cm
  let expected := stateVal (specKeccakRhoPi s)
  let ⟨_, hWp⟩ := rhoPi_wp_at_ret (p := entryProgForBody Captured.program 2) (cm := cm) (base := base)
    rfl hValid.1 (memInCallerScope_entry cm) hLen
  have hRuns : RunsV2 (entryProgForBody Captured.program 2) (fun o => o = .returned ⟨expected, cm⟩)
      (stateV2 (frameV2 2 0 0 (initLocalsLoop Captured.body_2 [stateVal s] 0 Captured.body_2.locals)) cm base) := by
    refine wpUntilV2_to_runsV2 ⟨_, wpUntilV2_mono (fun _ h => h) (fun _ h => False.elim h) (fun _ h => h) hWp⟩ ?_
    intro st ⟨ls, hS, hLs0, _⟩
    rw [hS]
    have hR : refsValidInMem base (.array tyU64 25) expected = true := by
      have h := refsValidInMem_stateVal base (specKeccakRhoPi s); rw [state_len_rhoPi] at h; exact h
    have hSp : valueAccessSpans base (.array tyU64 25) expected = [] := by
      have h := valueAccessSpans_stateVal base (specKeccakRhoPi s); rw [state_len_rhoPi] at h; exact h
    exact runsV2_done (evalStepV2_return_entry_any hValid.1 rfl rfl rfl rfl rfl rfl rfl hLs0 hR (by rw [hSp]; rfl)) rfl
  let ⟨_, hExec⟩ := execProgV2_of_runsV2 hInit hRuns
  let ⟨hWf, hBeh, hNdiv, hPost⟩ := spec_and_behaviorV2_of_exec_eq hExec
  exact ⟨hWf, hNdiv, hBeh, hPost _ rfl⟩

set_option maxRecDepth 4096 in
private theorem rhoPi_callee_returns {p : Program} {dst : Place} {t : BasicBlockId}
    {stack : List FrameState} {cm : CallerMemory} {base : MemoryState} {s : List UInt64}
    (hBody : Trusted.MirSemantics.getElem? p.bodies 2 = some Captured.body_2)
    (hCM : validCallerMemory cm = true)
    (hBaseScope : memInCallerScope cm base)
    (hLen : s.length = 25) :
    let expected := stateVal (specKeccakRhoPi s)
    ∃ fuel, wpUntilV2 p
      (CalleeReturnsV2 p 2 dst t stack cm (fun r memD => r = expected ∧ memD = base))
      (fun _ => False) (fun _ => False) fuel
      (mkStateV2 (calleeFrameV2 2
        (initLocalsLoop Captured.body_2 [stateVal s] 0 Captured.body_2.locals) dst t :: stack) cm base) := by
  intro expected
  let ⟨fuel, hWp⟩ := rhoPi_wp_at_ret (p := p) (cm := cm) (base := base) hBody hCM hBaseScope hLen
  have hLift := wpReachV2_lift_callee (dst := dst) (t := t) (stack := stack) hBody rhoPi_clean_leaf rfl rfl hWp
  refine ⟨fuel, wpUntilV2_mono ?_ (fun _ h => h) (fun _ h => h) hLift⟩
  intro st ⟨frEnd, mEnd, hS, _, _, ls, hFr, hLs0, hDealloc⟩
  cases hFr; rw [hS]
  refine ⟨setRetMeta (some dst) (some t) (frameV2 2 0 440 ls), Captured.body_2,
    _, .array tyU64 25, expected, base,
    rfl, rfl, rfl, rfl, ?_, hBody, rfl, rfl, rfl, rfl, rfl, rfl, hLs0, hDealloc,
    refs_stateVal_if base (specKeccakRhoPi s) (state_len_rhoPi s),
    spans_stateVal_if base (specKeccakRhoPi s) (state_len_rhoPi s),
    rfl, rfl⟩
  unfold activeFrameBody; exact hBody

/-! ## Body 3: `keccak::keccak_chi_iota` -/

private abbrev chiLane (i : Nat) : SymValV2 :=
  .binOp .bitXor (sLane i)
    (.binOp .bitAnd (.unOp .not (sLane (i - i % 5 + (i + 1) % 5)))
      (sLane (i - i % 5 + (i + 2) % 5)))

private abbrev chiIotaRetElems : List SymValV2 :=
  .binOp .bitXor (chiLane 0) (.arg 1) :: ((List.range 24).map fun k => chiLane (k + 1))

private abbrev chiIotaRetSv : SymValV2 := .array chiIotaRetElems
private abbrev chiIotaRetCuts : SymCutConfigV2 := ⟨[], [], [(0, 533)]⟩

set_option maxRecDepth 4096 in
private theorem chiIota_admitted :
    BodyStaticAdmittedV2 Captured.program Captured.body_3 = true := rfl

set_option maxRecDepth 4096 in
private theorem chiIota_clean_leaf :
    bodyIsCleanLeafV2 Captured.body_3 = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem chiIota_cut_summary :
    symCutSummary (symObsCheckValOnly chiIotaArgTys)
      (symExecTreeV2 Captured.body_3 chiIotaRetCuts 540 (initSymFrameV2 3 Captured.body_3) []) =
      some (0, 3, 0, 533, true, true,
        .val chiIotaRetSv :: .val (.arg 0) :: .val (.arg 1) :: List.replicate 177 .dead) := rfl

private theorem chiIota_ret_eval {base : MemoryState} {b : List UInt64} {rc : UInt64} (hLen : b.length = 25) :
    chiIotaRetSv.evalFrom [stateVal b, u64Val rc] base = some (stateVal (specKeccakChiIota b rc)) := by
  have hArg0 : (SymValV2.arg 0).evalFrom [stateVal b, u64Val rc] base = some (stateVal b) := by
    rw [SymValV2.evalFrom_arg]; rfl
  have hArg1 : (SymValV2.arg 1).evalFrom [stateVal b, u64Val rc] base = some (u64Val rc) := by
    rw [SymValV2.evalFrom_arg]; rfl
  let lane : Nat → UInt64 := fun i => listGetD b i 0
  have hL : ∀ k, k < 25 → (sLane k).evalFrom [stateVal b, u64Val rc] base = some (u64Val (lane k)) :=
    fun k hk => eval_projIndex_stateVal hArg0 hLen hk
  have hChi : ∀ i, i < 25 →
      (chiLane i).evalFrom [stateVal b, u64Val rc] base =
        some (u64Val (lane i ^^^ (~~~ lane (i - i % 5 + (i + 1) % 5) &&& lane (i - i % 5 + (i + 2) % 5)))) := by
    intro i hi
    exact eval_u64_xor (hL i hi)
      (eval_u64_and (eval_u64_not (hL _ (by omega))) (hL _ (by omega)))
  have h0 : (SymValV2.binOp .bitXor (chiLane 0) (.arg 1)).evalFrom [stateVal b, u64Val rc] base =
      some (u64Val ((lane 0 ^^^ (~~~ lane 1 &&& lane 2)) ^^^ rc)) :=
    eval_u64_xor (hChi 0 (by decide)) hArg1
  have hCons := evalSymValsV2From_cons [stateVal b, u64Val rc] base
  rw [SymValV2.evalFrom_array]
  dsimp only [chiIotaRetElems, specKeccakChiIota, List.range, List.range.loop, List.map, Spec.Model.listSet, listGetD]
  have hNil : evalSymValsV2From [stateVal b, u64Val rc] base [] = some [] := rfl
  have hAll :=
    hCons _ _ _ _ h0 (hCons _ _ _ _ (hChi 1 (by decide))
    (hCons _ _ _ _ (hChi 2 (by decide)) (hCons _ _ _ _ (hChi 3 (by decide))
    (hCons _ _ _ _ (hChi 4 (by decide)) (hCons _ _ _ _ (hChi 5 (by decide))
    (hCons _ _ _ _ (hChi 6 (by decide)) (hCons _ _ _ _ (hChi 7 (by decide))
    (hCons _ _ _ _ (hChi 8 (by decide)) (hCons _ _ _ _ (hChi 9 (by decide))
    (hCons _ _ _ _ (hChi 10 (by decide)) (hCons _ _ _ _ (hChi 11 (by decide))
    (hCons _ _ _ _ (hChi 12 (by decide)) (hCons _ _ _ _ (hChi 13 (by decide))
    (hCons _ _ _ _ (hChi 14 (by decide)) (hCons _ _ _ _ (hChi 15 (by decide))
    (hCons _ _ _ _ (hChi 16 (by decide)) (hCons _ _ _ _ (hChi 17 (by decide))
    (hCons _ _ _ _ (hChi 18 (by decide)) (hCons _ _ _ _ (hChi 19 (by decide))
    (hCons _ _ _ _ (hChi 20 (by decide)) (hCons _ _ _ _ (hChi 21 (by decide))
    (hCons _ _ _ _ (hChi 22 (by decide)) (hCons _ _ _ _ (hChi 23 (by decide))
    (hCons _ _ _ _ (hChi 24 (by decide)) hNil))))))))))))))))))))))))
  rw [hAll]; rfl

set_option maxRecDepth 4096 in
private theorem chiIota_wp_at_ret {p : Program} {cm : CallerMemory} {base : MemoryState}
    {b : List UInt64} {rc : UInt64}
    (hBody : Trusted.MirSemantics.getElem? p.bodies 3 = some Captured.body_3)
    (hCM : validCallerMemory cm = true)
    (hBaseScope : memInCallerScope cm base)
    (hLen : b.length = 25) :
    let args : List Val := [stateVal b, u64Val rc]
    let expected := stateVal (specKeccakChiIota b rc)
    ∃ fuel, wpReachV2 p
      (fun st => ∃ ls, st = stateV2 (frameV2 3 0 533 ls) cm base ∧
        Trusted.MirSemantics.getElem? ls 0 = some (.immediate (some expected)) ∧
        deallocateFrameLocalsV2 base ls = .ok base)
      fuel
      (stateV2 (frameV2 3 0 0 (initLocalsLoop Captured.body_3 args 0 Captured.body_3.locals)) cm base) := by
  intro args expected
  have hChkB : checkValV2 (stateVal b) (.array tyU64 25) = true := by
    have hC := checkValV2_stateVal b; rw [hLen] at hC; exact hC
  have hMatch : checkArgsMatchV2 args chiIotaArgTys = true := by
    dsimp only [args, chiIotaArgTys, checkArgsMatchV2]; rw [hChkB, checkValV2_u64Val rc]; rfl
  have hArgLen : ∀ k, k < Captured.body_3.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? args k = some v := by
    intro k hk; cases k with | zero => exact ⟨_, rfl⟩ | succ k1 =>
    cases k1 with | zero => exact ⟨_, rfl⟩ | succ k2 =>
    exact False.elim (Nat.not_lt_zero k2 (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))
  let stopP : State → Prop := fun st =>
    ∃ ls, st = stateV2 (frameV2 3 0 533 ls) cm base ∧
      Trusted.MirSemantics.getElem? ls 0 = some (.immediate (some expected)) ∧
      deallocateFrameLocalsV2 base ls = .ok base
  let onCB : BasicBlockId → FrameState → MemoryState → Prop := fun _ fr ms => stopP (stateV2 fr cm ms)
  let ⟨fr, obs, hTree, hDef, hBlk, hSt, hMem, hObs, hLocs⟩ := symCutSummary_sound chiIota_cut_summary
  have hConc0 := initSymFrameV2_concretizeFrom (defId := 3) (body := Captured.body_3) (base := base) hArgLen
  refine symExecTreeV2WithTrees_wpUntilOkV2 (p := p) (body := Captured.body_3)
    (q := ⟨args, cm⟩) (base := base) (cuts := chiIotaRetCuts) (stop := stopP)
    (post := fun _ => False) (onCutBlock := onCB) (onCutCall := fun _ _ _ _ _ _ => False)
    hCM hBaseScope
    (fun _ fr ms h => ⟨0, wpUntilV2_stop h⟩) (fun _ _ _ _ _ _ h => False.elim h)
    hBody rfl (initSymFrameV2_locals_wf 3 Captured.body_3) hConc0 hTree ?_
  have hRet := chiIota_ret_eval (base := base) (rc := rc) hLen
  have hSl0 : (SymSlotV2.val chiIotaRetSv).concretizeFrom args base = some (.immediate (some expected)) := by
    dsimp only [SymSlotV2.concretizeFrom]; rw [hRet]
  have hSl1 : (SymSlotV2.val (.arg 0)).concretizeFrom args base = some (.immediate (some (stateVal b))) := by
    dsimp only [SymSlotV2.concretizeFrom]; rw [SymValV2.evalFrom_arg]; rfl
  have hSl2 : (SymSlotV2.val (.arg 1)).concretizeFrom args base = some (.immediate (some (u64Val rc))) := by
    dsimp only [SymSlotV2.concretizeFrom]; rw [SymValV2.evalFrom_arg]; rfl
  have hConcEnd : concretizeLocalsV2From args base fr.locals =
      some (.immediate (some expected) :: .immediate (some (stateVal b)) ::
        .immediate (some (u64Val rc)) :: List.replicate 177 .dead) := by
    unfold concretizeLocalsV2From
    rw [binTreeToListMapOpt_eq_listMapOpt, hLocs]
    exact listMapOpt_symSlot_cons _ _ _ _ hSl0
      (listMapOpt_symSlot_cons _ _ _ _ hSl1
      (listMapOpt_symSlot_cons _ _ _ _ hSl2
        (listMapOpt_symSlot_replicate_dead args base 177)))
  refine ⟨symObsCheckValOnly_sound hMatch hObs,
          base, frameV2 3 0 533 (.immediate (some expected) :: .immediate (some (stateVal b)) ::
            .immediate (some (u64Val rc)) :: List.replicate 177 .dead),
          ?_, ?_, _, rfl, rfl, deallocateFrameLocalsV2_of_concretize hConcEnd⟩
  · rw [hMem]; rfl
  · dsimp only [SymFrameV2.concretizeFrom]; rw [hConcEnd, hDef, hBlk, hSt]

set_option maxRecDepth 4096 in
private theorem chiIota_verified (q : Query) (hValid : ValidEntryArgsV2 Captured.body_3 q) :
    ∃ (b : List UInt64) (rc : UInt64),
      q.args = [stateVal b, u64Val rc] ∧ b.length = 25 ∧
      WellFormedV2 (entryProgForBody Captured.program 3) q ∧
      returnsExact Captured.program 3 q ⟨stateVal (specKeccakChiIota b rc), q.callerMem⟩ := by
  have hArgTys : (Captured.body_3.locals.drop 1).take Captured.body_3.argumentCount = chiIotaArgTys := rfl
  have hMatch : checkArgsMatchV2 q.args chiIotaArgTys = true := by rw [← hArgTys]; exact hValid.2.1
  rcases q with ⟨args, cm⟩
  cases args with | nil => cases hMatch | cons a0 r1 =>
  have hP0 := (Bool.and_eq_true _ _).mp hMatch
  cases r1 with | nil => cases hP0.2 | cons a1 r2 =>
  have hP1 := (Bool.and_eq_true _ _).mp hP0.2
  cases r2 with | cons _ _ => cases hP1.2 | nil =>
  let ⟨b, hLen, hEqB⟩ := checkValV2_u64Array_inv hP0.1
  let ⟨rcBits, hEqRc, hRcLt, _⟩ := checkValV2_uint_inv hP1.1
  let rc : UInt64 := UInt64.ofNat rcBits.toNat
  have hRcVal : a1 = u64Val rc := by
    rw [hEqRc]; dsimp only [u64Val]
    apply congrArg Val.scalar; apply congrArg (ScalarVal.mk .i64 false)
    apply bitVec_eq_of_toNat_eq
    have hToNat : rc.toNat = rcBits.toNat := by
      change rcBits.toNat % Nat.pow 2 64 = rcBits.toNat; exact Nat.mod_eq_of_lt hRcLt
    rw [hToNat, bv_toNat_ofNat_of_lt (Nat.lt_trans hRcLt (by decide))]
  subst hEqB; subst hRcVal
  refine ⟨b, rc, rfl, hLen, ?_⟩
  let ctx : BodyCtx := ⟨Captured.program, 3, Captured.body_3⟩
  have hInit := ctx.initStateV2_ok_frameV2 rfl chiIota_admitted hValid rfl
  let base := entryMemoryWithCaller cm
  let expected := stateVal (specKeccakChiIota b rc)
  let ⟨_, hWp⟩ := chiIota_wp_at_ret (p := entryProgForBody Captured.program 3) (cm := cm) (base := base)
    (rc := rc) rfl hValid.1 (memInCallerScope_entry cm) hLen
  have hRuns : RunsV2 (entryProgForBody Captured.program 3) (fun o => o = .returned ⟨expected, cm⟩)
      (stateV2 (frameV2 3 0 0 (initLocalsLoop Captured.body_3 [stateVal b, u64Val rc] 0 Captured.body_3.locals)) cm base) := by
    refine wpUntilV2_to_runsV2 ⟨_, wpUntilV2_mono (fun _ h => h) (fun _ h => False.elim h) (fun _ h => h) hWp⟩ ?_
    intro st ⟨ls, hS, hLs0, _⟩
    rw [hS]
    have hR : refsValidInMem base (.array tyU64 25) expected = true := by
      have h := refsValidInMem_stateVal base (specKeccakChiIota b rc); rw [state_len_chiIota] at h; exact h
    have hSp : valueAccessSpans base (.array tyU64 25) expected = [] := by
      have h := valueAccessSpans_stateVal base (specKeccakChiIota b rc); rw [state_len_chiIota] at h; exact h
    exact runsV2_done (evalStepV2_return_entry_any hValid.1 rfl rfl rfl rfl rfl rfl rfl hLs0 hR (by rw [hSp]; rfl)) rfl
  let ⟨_, hExec⟩ := execProgV2_of_runsV2 hInit hRuns
  let ⟨hWf, hBeh, hNdiv, hPost⟩ := spec_and_behaviorV2_of_exec_eq hExec
  exact ⟨hWf, hNdiv, hBeh, hPost _ rfl⟩

set_option maxRecDepth 4096 in
private theorem chiIota_callee_returns {p : Program} {dst : Place} {t : BasicBlockId}
    {stack : List FrameState} {cm : CallerMemory} {base : MemoryState} {b : List UInt64} {rc : UInt64}
    (hBody : Trusted.MirSemantics.getElem? p.bodies 3 = some Captured.body_3)
    (hCM : validCallerMemory cm = true)
    (hBaseScope : memInCallerScope cm base)
    (hLen : b.length = 25) :
    let expected := stateVal (specKeccakChiIota b rc)
    ∃ fuel, wpUntilV2 p
      (CalleeReturnsV2 p 3 dst t stack cm (fun r memD => r = expected ∧ memD = base))
      (fun _ => False) (fun _ => False) fuel
      (mkStateV2 (calleeFrameV2 3
        (initLocalsLoop Captured.body_3 [stateVal b, u64Val rc] 0 Captured.body_3.locals) dst t :: stack) cm base) := by
  intro expected
  let ⟨fuel, hWp⟩ := chiIota_wp_at_ret (p := p) (cm := cm) (base := base) (rc := rc) hBody hCM hBaseScope hLen
  have hLift := wpReachV2_lift_callee (dst := dst) (t := t) (stack := stack) hBody chiIota_clean_leaf rfl rfl hWp
  refine ⟨fuel, wpUntilV2_mono ?_ (fun _ h => h) (fun _ h => h) hLift⟩
  intro st ⟨frEnd, mEnd, hS, _, _, ls, hFr, hLs0, hDealloc⟩
  cases hFr; rw [hS]
  have hR : refsValidInMem base (.array tyU64 25) expected = true := by
    have h := refsValidInMem_stateVal base (specKeccakChiIota b rc); rw [state_len_chiIota] at h; exact h
  have hSp : valueAccessSpans base (.array tyU64 25) expected = [] := by
    have h := valueAccessSpans_stateVal base (specKeccakChiIota b rc); rw [state_len_chiIota] at h; exact h
  refine ⟨setRetMeta (some dst) (some t) (frameV2 3 0 533 ls), Captured.body_3,
    _, .array tyU64 25, expected, base,
    rfl, rfl, rfl, rfl, ?_, hBody, rfl, rfl, rfl, rfl, rfl, rfl, hLs0, hDealloc, hR, ?_, rfl, rfl⟩
  · unfold activeFrameBody; exact hBody
  · change spansPairwiseDisjoint (valueAccessSpans base (.array tyU64 25) expected) = true; rw [hSp]; rfl

/-! ## Body 4: `keccak::keccak_round` -/

set_option maxRecDepth 4096 in
private theorem keccakRc_call_admitted : bodyCallAdmittedV2 Captured.body_0 = true := rfl

set_option maxRecDepth 4096 in
private theorem theta_call_admitted : bodyCallAdmittedV2 Captured.body_1 = true := rfl

set_option maxRecDepth 4096 in
private theorem rhoPi_call_admitted : bodyCallAdmittedV2 Captured.body_2 = true := rfl

set_option maxRecDepth 4096 in
private theorem chiIota_call_admitted : bodyCallAdmittedV2 Captured.body_3 = true := rfl

set_option maxRecDepth 4096 in
private theorem keccakRound_call_admitted : bodyCallAdmittedV2 Captured.body_4 = true := rfl

set_option maxRecDepth 4096 in
private theorem keccakRound_admitted :
    BodyStaticAdmittedV2 Captured.program Captured.body_4 = true := rfl

set_option maxRecDepth 4096 in
private theorem keccakRound_exec {p : Program} {stack : List FrameState}
    {retDest : Option Place} {retTarget : Option BasicBlockId}
    {cm : CallerMemory} {base : MemoryState} {s : List UInt64} {rc : UInt64}
    (hB1 : Trusted.MirSemantics.getElem? p.bodies 1 = some Captured.body_1)
    (hB2 : Trusted.MirSemantics.getElem? p.bodies 2 = some Captured.body_2)
    (hB3 : Trusted.MirSemantics.getElem? p.bodies 3 = some Captured.body_3)
    (hB4 : Trusted.MirSemantics.getElem? p.bodies 4 = some Captured.body_4)
    (hVt : p.vtables = [])
    (hCM : validCallerMemory cm = true)
    (hBaseScope : memInCallerScope cm base)
    (hLen : s.length = 25) :
    let s3 := specKeccakRound s rc
    let lsEnd : List LocalSlot :=
      [.immediate (some (stateVal s3)), .immediate (some (stateVal s)), .immediate (some (u64Val rc)),
       .dead, .dead, .dead, .dead]
    ∃ fuel, wpUntilV2 p
      (fun st => st = mkStateV2 (setRetMeta retDest retTarget (frameV2 4 3 2 lsEnd) :: stack) cm base)
      (fun _ => False) (fun _ => False) fuel
      (mkStateV2 (setRetMeta retDest retTarget
        (frameV2 4 0 0 (initLocalsLoop Captured.body_4 [stateVal s, u64Val rc] 0 Captured.body_4.locals)) :: stack)
        cm base) := by
  intro s3 lsEnd
  let s1 := specKeccakTheta s
  let s2 := specKeccakRhoPi s1
  have hChkS : checkValV2 (stateVal s) (.array tyU64 25) = true := by
    have hC := checkValV2_stateVal s; rw [hLen] at hC; exact hC
  have hChkS1 : checkValV2 (stateVal s1) (.array tyU64 25) = true := by
    have hC := checkValV2_stateVal s1; rw [state_len_theta] at hC; exact hC
  have hChkS2 : checkValV2 (stateVal s2) (.array tyU64 25) = true := by
    have hC := checkValV2_stateVal s2; rw [state_len_rhoPi] at hC; exact hC
  have hChkS3 : checkValV2 (stateVal s3) (.array tyU64 25) = true := by
    have hC := checkValV2_stateVal s3; rw [state_len_round] at hC; exact hC
  have hChkRc : checkValV2 (u64Val rc) tyU64 = true := checkValV2_u64Val rc
  have hRefsS : refsValidInMemList base [.array tyU64 25] [stateVal s] = true := by
    dsimp only [refsValidInMemList]; rw [← hLen, refsValidInMem_stateVal]; rfl
  have hSpansS : spansPairwiseDisjoint (valueAccessSpansList base [.array tyU64 25] [stateVal s]) = true := by
    change spansPairwiseDisjoint (refAccessSpans (.array tyU64 25) (stateVal s) ++ []) = true
    rw [← hLen, refAccessSpans_stateVal]; rfl
  have hRefsS1 : refsValidInMemList base [.array tyU64 25] [stateVal s1] = true := by
    dsimp only [refsValidInMemList]
    have hR := refsValidInMem_stateVal base s1; rw [state_len_theta] at hR; rw [hR]; rfl
  have hSpansS1 : spansPairwiseDisjoint (valueAccessSpansList base [.array tyU64 25] [stateVal s1]) = true := by
    change spansPairwiseDisjoint (refAccessSpans (.array tyU64 25) (stateVal s1) ++ []) = true
    have hSp := refAccessSpans_stateVal s1; rw [state_len_theta] at hSp; rw [hSp]; rfl
  have hRefsS2Rc : refsValidInMemList base [.array tyU64 25, tyU64] [stateVal s2, u64Val rc] = true := by
    dsimp only [refsValidInMemList]
    have hR := refsValidInMem_stateVal base s2; rw [state_len_rhoPi] at hR; rw [hR]; rfl
  have hSpansS2Rc : spansPairwiseDisjoint (valueAccessSpansList base [.array tyU64 25, tyU64] [stateVal s2, u64Val rc]) = true := by
    change spansPairwiseDisjoint (refAccessSpans (.array tyU64 25) (stateVal s2) ++ []) = true
    have hSp := refAccessSpans_stateVal s2; rw [state_len_rhoPi] at hSp; rw [hSp]; rfl
  let stopP : State → Prop := fun st =>
    st = mkStateV2 (setRetMeta retDest retTarget (frameV2 4 3 2 lsEnd) :: stack) cm base
  let mkF : BasicBlockId → Nat → List LocalSlot → FrameState :=
    fun bb st ls => setRetMeta retDest retTarget (frameV2 4 bb st ls)
  -- Local snapshots
  let ls03 : List LocalSlot := [.immediate none, .immediate (some (stateVal s)), .immediate (some (u64Val rc)),
    .immediate none, .immediate none, .immediate none, .dead]
  let ls04 : List LocalSlot := [.immediate none, .immediate (some (stateVal s)), .immediate (some (u64Val rc)),
    .immediate none, .immediate none, .immediate (some (stateVal s)), .dead]
  let ls04After : List LocalSlot := [.immediate none, .immediate (some (stateVal s)), .immediate (some (u64Val rc)),
    .immediate none, .immediate none, .immediate none, .dead]
  let ls10 : List LocalSlot := [.immediate none, .immediate (some (stateVal s)), .immediate (some (u64Val rc)),
    .immediate none, .immediate (some (stateVal s1)), .immediate none, .dead]
  let ls11 : List LocalSlot := [.immediate none, .immediate (some (stateVal s)), .immediate (some (u64Val rc)),
    .immediate none, .immediate (some (stateVal s1)), .dead, .dead]
  let ls11After : List LocalSlot := [.immediate none, .immediate (some (stateVal s)), .immediate (some (u64Val rc)),
    .immediate none, .immediate none, .dead, .dead]
  let ls20 : List LocalSlot := [.immediate none, .immediate (some (stateVal s)), .immediate (some (u64Val rc)),
    .immediate (some (stateVal s2)), .immediate none, .dead, .dead]
  let ls22 : List LocalSlot := [.immediate none, .immediate (some (stateVal s)), .immediate (some (u64Val rc)),
    .immediate (some (stateVal s2)), .dead, .dead, .immediate none]
  let ls23 : List LocalSlot := [.immediate none, .immediate (some (stateVal s)), .immediate (some (u64Val rc)),
    .immediate (some (stateVal s2)), .dead, .dead, .immediate (some (u64Val rc))]
  let ls23After : List LocalSlot := [.immediate none, .immediate (some (stateVal s)), .immediate (some (u64Val rc)),
    .immediate none, .dead, .dead, .immediate none]
  let ls30 : List LocalSlot := [.immediate (some (stateVal s3)), .immediate (some (stateVal s)), .immediate (some (u64Val rc)),
    .immediate none, .dead, .dead, .immediate none]
  let ls31 : List LocalSlot := [.immediate (some (stateVal s3)), .immediate (some (stateVal s)), .immediate (some (u64Val rc)),
    .immediate none, .dead, .dead, .dead]
  -- Helper for body_4 steps
  have hBody4 : ∀ bb st ls, activeFrameBody p (mkF bb st ls) = some Captured.body_4 := by
    intro bb st ls; unfold activeFrameBody; exact hB4
  -- bb3: storageDead 6, storageDead 3 -> stop
  have hFrom30 : wpUntilV2 p stopP (fun _ => False) (fun _ => False) 2 (mkStateV2 (mkF 3 0 ls30 :: stack) cm base) := by
    have hS0 : evalStepV2 p (mkStateV2 (mkF 3 0 ls30 :: stack) cm base) =
        .step (mkStateV2 (mkF 3 1 ls31 :: stack) cm base) := by
      unfold evalStepV2; dsimp only [mkF, setRetMeta, frameV2, activeFrameBody]; rw [hB4]; cases stack <;> rfl
    have hS1 : evalStepV2 p (mkStateV2 (mkF 3 1 ls31 :: stack) cm base) =
        .step (mkStateV2 (mkF 3 2 lsEnd :: stack) cm base) := by
      unfold evalStepV2; dsimp only [mkF, setRetMeta, frameV2, activeFrameBody]; rw [hB4]; cases stack <;> rfl
    exact wpUntilV2_step_eq hS0 (wpUntilV2_step_eq hS1 (wpUntilV2_stop rfl))
  -- bb2 call 3 (`keccak_chi_iota`)
  have hCall3 : evalStepV2 p (mkStateV2 (mkF 2 3 ls23 :: stack) cm base) =
      .step (mkStateV2 (calleeFrameV2 3
        (initLocalsLoop Captured.body_3 [stateVal s2, u64Val rc] 0 Captured.body_3.locals) ⟨0, []⟩ 3 ::
        mkF 2 3 ls23After :: stack) cm base) :=
    evalStepV2_call_ok (p := p) (caller := mkF 2 3 ls23) (rest := stack) (cm := cm)
      (mem := base) (mem1 := base) (body := Captured.body_4) (calleeBody := Captured.body_3)
      (dstTy := .array tyU64 25) (retTy := .array tyU64 25)
      (typedArgs := [(.array tyU64 25, stateVal s2), (tyU64, u64Val rc)])
      (locals1 := ls23After) (dslot := .immediate none)
      (hBody4 2 3 ls23) rfl rfl rfl rfl (fun _ h => by cases h) rfl rfl rfl rfl hB3 chiIota_call_admitted rfl rfl rfl rfl
      (fun h => by cases h) rfl
      (by change (checkValV2 (stateVal s2) (.array tyU64 25) && (checkValV2 (u64Val rc) tyU64 && true)) = true; rw [hChkS2, hChkRc]; rfl)
      hRefsS2Rc hSpansS2Rc (hVt := by rw [hVt]; rfl)
  have hSum3 := chiIota_callee_returns (p := p) (dst := ⟨0, []⟩) (t := 3)
    (stack := mkF 2 3 ls23After :: stack) (cm := cm) (base := base) (b := s2) (rc := rc)
    hB3 hCM hBaseScope (state_len_rhoPi s1)
  have hFrom23 : ∃ f, wpUntilV2 p stopP (fun _ => False) (fun _ => False) f
      (mkStateV2 (mkF 2 3 ls23 :: stack) cm base) := by
    refine wpUntilV2_call (p := p) hCall3 (hBody4 2 3 ls23After) rfl rfl rfl rfl rfl hSum3 ?_
    intro r memD ⟨hR, hM⟩; rw [hR, hM]
    have hEqS3 : specKeccakChiIota s2 rc = s3 := by unfold s3 specKeccakRound; rfl
    rw [hEqS3]
    exact ⟨ls30, base, writePlaceV2_imm_ok hChkS3 rfl rfl, 2, hFrom30⟩
  -- bb2 stmts 0, 1, 2
  have hFrom20 : ∃ f, wpUntilV2 p stopP (fun _ => False) (fun _ => False) f
      (mkStateV2 (mkF 2 0 ls20 :: stack) cm base) := by
    let ⟨f23, h23⟩ := hFrom23
    have hS0 : evalStepV2 p (mkStateV2 (mkF 2 0 ls20 :: stack) cm base) =
        .step (mkStateV2 (mkF 2 1 (ls20.set 4 .dead) :: stack) cm base) := by
      unfold evalStepV2; dsimp only [mkF, setRetMeta, frameV2, activeFrameBody]; rw [hB4]; cases stack <;> rfl
    have hS1 : evalStepV2 p (mkStateV2 (mkF 2 1 (ls20.set 4 .dead) :: stack) cm base) =
        .step (mkStateV2 (mkF 2 2 ls22 :: stack) cm base) := by
      unfold evalStepV2; dsimp only [mkF, setRetMeta, frameV2, activeFrameBody]; rw [hB4]; cases stack <;> rfl
    have hS2 : evalStepV2 p (mkStateV2 (mkF 2 2 ls22 :: stack) cm base) =
        .step (mkStateV2 (mkF 2 3 ls23 :: stack) cm base) := by
      unfold evalStepV2; dsimp only [mkF, setRetMeta, frameV2, activeFrameBody]; rw [hB4]
      change attachCallers stack (evalStatementV2 Captured.body_4 (mkF 2 2 ls22) base cm
        (.assign ⟨6, []⟩ (.use (.copy ⟨2, []⟩)))) = _
      rw [evalStatementV2_assign_ok (body := Captured.body_4) (frame := mkF 2 2 ls22)
        (mem := base) (cm := cm) (dst := ⟨6, []⟩) (rv := .use (.copy ⟨2, []⟩))
        rfl rfl (evalRvalueV2_use_ok rfl rfl) (writePlaceDestV2_local_imm_ok hChkRc rfl rfl) rfl]
      cases stack <;> rfl
    exact ⟨f23 + 3, wpUntilV2_step_eq hS0 (wpUntilV2_step_eq hS1 (wpUntilV2_step_eq hS2 h23))⟩
  -- bb1 call 2 (`keccak_rho_pi`)
  have hCall2 : evalStepV2 p (mkStateV2 (mkF 1 1 ls11 :: stack) cm base) =
      .step (mkStateV2 (calleeFrameV2 2
        (initLocalsLoop Captured.body_2 [stateVal s1] 0 Captured.body_2.locals) ⟨3, []⟩ 2 ::
        mkF 1 1 ls11After :: stack) cm base) :=
    evalStepV2_call_ok (p := p) (caller := mkF 1 1 ls11) (rest := stack) (cm := cm)
      (mem := base) (mem1 := base) (body := Captured.body_4) (calleeBody := Captured.body_2)
      (dstTy := .array tyU64 25) (retTy := .array tyU64 25)
      (typedArgs := [(.array tyU64 25, stateVal s1)])
      (locals1 := ls11After) (dslot := .immediate none)
      (hBody4 1 1 ls11) rfl rfl rfl rfl (fun _ h => by cases h) rfl rfl rfl rfl hB2 rhoPi_call_admitted rfl rfl rfl rfl
      (fun h => by cases h) rfl
      (by change (checkValV2 (stateVal s1) (.array tyU64 25) && true) = true; rw [hChkS1]; rfl)
      hRefsS1 hSpansS1 (hVt := by rw [hVt]; rfl)
  have hSum2 := rhoPi_callee_returns (p := p) (dst := ⟨3, []⟩) (t := 2)
    (stack := mkF 1 1 ls11After :: stack) (cm := cm) (base := base) (s := s1)
    hB2 hCM hBaseScope (state_len_theta s)
  have hFrom10 : ∃ f, wpUntilV2 p stopP (fun _ => False) (fun _ => False) f
      (mkStateV2 (mkF 1 0 ls10 :: stack) cm base) := by
    have hFrom11 : ∃ f, wpUntilV2 p stopP (fun _ => False) (fun _ => False) f
        (mkStateV2 (mkF 1 1 ls11 :: stack) cm base) := by
      refine wpUntilV2_call (p := p) hCall2 (hBody4 1 1 ls11After) rfl rfl rfl rfl rfl hSum2 ?_
      intro r memD ⟨hR, hM⟩; rw [hR, hM]
      let ⟨f20, h20⟩ := hFrom20
      exact ⟨ls20, base, writePlaceV2_imm_ok hChkS2 rfl rfl, f20, h20⟩
    let ⟨f11, h11⟩ := hFrom11
    have hS0 : evalStepV2 p (mkStateV2 (mkF 1 0 ls10 :: stack) cm base) =
        .step (mkStateV2 (mkF 1 1 ls11 :: stack) cm base) := by
      unfold evalStepV2; dsimp only [mkF, setRetMeta, frameV2, activeFrameBody]; rw [hB4]; cases stack <;> rfl
    exact ⟨f11 + 1, wpUntilV2_step_eq hS0 h11⟩
  -- bb0 call 1 (`keccak_theta`)
  have hCall1 : evalStepV2 p (mkStateV2 (mkF 0 4 ls04 :: stack) cm base) =
      .step (mkStateV2 (calleeFrameV2 1
        (initLocalsLoop Captured.body_1 [stateVal s] 0 Captured.body_1.locals) ⟨4, []⟩ 1 ::
        mkF 0 4 ls04After :: stack) cm base) :=
    evalStepV2_call_ok (p := p) (caller := mkF 0 4 ls04) (rest := stack) (cm := cm)
      (mem := base) (mem1 := base) (body := Captured.body_4) (calleeBody := Captured.body_1)
      (dstTy := .array tyU64 25) (retTy := .array tyU64 25)
      (typedArgs := [(.array tyU64 25, stateVal s)])
      (locals1 := ls04After) (dslot := .immediate none)
      (hBody4 0 4 ls04) rfl rfl rfl rfl (fun _ h => by cases h) rfl rfl rfl rfl hB1 theta_call_admitted rfl rfl rfl rfl
      (fun h => by cases h) rfl
      (by change (checkValV2 (stateVal s) (.array tyU64 25) && true) = true; rw [hChkS]; rfl)
      hRefsS hSpansS (hVt := by rw [hVt]; rfl)
  have hSum1 := theta_callee_returns (p := p) (dst := ⟨4, []⟩) (t := 1)
    (stack := mkF 0 4 ls04After :: stack) (cm := cm) (base := base) (s := s)
    hB1 hCM hBaseScope hLen
  have hFrom04 : ∃ f, wpUntilV2 p stopP (fun _ => False) (fun _ => False) f
      (mkStateV2 (mkF 0 4 ls04 :: stack) cm base) := by
    refine wpUntilV2_call (p := p) hCall1 (hBody4 0 4 ls04After) rfl rfl rfl rfl rfl hSum1 ?_
    intro r memD ⟨hR, hM⟩; rw [hR, hM]
    let ⟨f10, h10⟩ := hFrom10
    exact ⟨ls10, base, writePlaceV2_imm_ok hChkS1 rfl rfl, f10, h10⟩
  let ⟨f04, h04⟩ := hFrom04
  have hS0 : evalStepV2 p (mkStateV2 (mkF 0 0 (initLocalsLoop Captured.body_4 [stateVal s, u64Val rc] 0 Captured.body_4.locals) :: stack) cm base) =
      .step (mkStateV2 (mkF 0 1 [.immediate none, .immediate (some (stateVal s)), .immediate (some (u64Val rc)),
        .immediate none, .dead, .dead, .dead] :: stack) cm base) := by
    unfold evalStepV2; dsimp only [mkF, setRetMeta, frameV2, activeFrameBody]; rw [hB4]; cases stack <;> rfl
  have hS1 : evalStepV2 p (mkStateV2 (mkF 0 1 [.immediate none, .immediate (some (stateVal s)), .immediate (some (u64Val rc)),
        .immediate none, .dead, .dead, .dead] :: stack) cm base) =
      .step (mkStateV2 (mkF 0 2 [.immediate none, .immediate (some (stateVal s)), .immediate (some (u64Val rc)),
        .immediate none, .immediate none, .dead, .dead] :: stack) cm base) := by
    unfold evalStepV2; dsimp only [mkF, setRetMeta, frameV2, activeFrameBody]; rw [hB4]; cases stack <;> rfl
  have hS2 : evalStepV2 p (mkStateV2 (mkF 0 2 [.immediate none, .immediate (some (stateVal s)), .immediate (some (u64Val rc)),
        .immediate none, .immediate none, .dead, .dead] :: stack) cm base) =
      .step (mkStateV2 (mkF 0 3 ls03 :: stack) cm base) := by
    unfold evalStepV2; dsimp only [mkF, setRetMeta, frameV2, activeFrameBody]; rw [hB4]; cases stack <;> rfl
  have hS3 : evalStepV2 p (mkStateV2 (mkF 0 3 ls03 :: stack) cm base) =
      .step (mkStateV2 (mkF 0 4 ls04 :: stack) cm base) := by
    unfold evalStepV2; dsimp only [mkF, setRetMeta, frameV2, activeFrameBody]; rw [hB4]
    change attachCallers stack (evalStatementV2 Captured.body_4 (mkF 0 3 ls03) base cm
      (.assign ⟨5, []⟩ (.use (.copy ⟨1, []⟩)))) = _
    rw [evalStatementV2_assign_ok (body := Captured.body_4) (frame := mkF 0 3 ls03)
      (mem := base) (cm := cm) (dst := ⟨5, []⟩) (rv := .use (.copy ⟨1, []⟩))
      rfl rfl (evalRvalueV2_use_ok rfl rfl) (writePlaceDestV2_local_imm_ok hChkS rfl rfl) rfl]
    cases stack <;> rfl
  exact ⟨f04 + 4, wpUntilV2_step_eq hS0 (wpUntilV2_step_eq hS1 (wpUntilV2_step_eq hS2 (wpUntilV2_step_eq hS3 h04)))⟩

private theorem keccakRound_verified (q : Query) (hValid : ValidEntryArgsV2 Captured.body_4 q) :
    ∃ (s : List UInt64) (rc : UInt64),
      q.args = [stateVal s, u64Val rc] ∧ s.length = 25 ∧
      WellFormedV2 (entryProgForBody Captured.program 4) q ∧
      returnsExact Captured.program 4 q ⟨stateVal (specKeccakRound s rc), q.callerMem⟩ := by
  have hArgTys : (Captured.body_4.locals.drop 1).take Captured.body_4.argumentCount = chiIotaArgTys := rfl
  have hMatch : checkArgsMatchV2 q.args chiIotaArgTys = true := by rw [← hArgTys]; exact hValid.2.1
  rcases q with ⟨args, cm⟩
  cases args with | nil => cases hMatch | cons a0 r1 =>
  have hP0 := (Bool.and_eq_true _ _).mp hMatch
  cases r1 with | nil => cases hP0.2 | cons a1 r2 =>
  have hP1 := (Bool.and_eq_true _ _).mp hP0.2
  cases r2 with | cons _ _ => cases hP1.2 | nil =>
  let ⟨s, hLen, hEqS⟩ := checkValV2_u64Array_inv hP0.1
  let ⟨rcBits, hEqRc, hRcLt, _⟩ := checkValV2_uint_inv hP1.1
  let rc : UInt64 := UInt64.ofNat rcBits.toNat
  have hRcVal : a1 = u64Val rc := by
    rw [hEqRc]; dsimp only [u64Val]
    apply congrArg Val.scalar; apply congrArg (ScalarVal.mk .i64 false)
    apply bitVec_eq_of_toNat_eq
    have hToNat : rc.toNat = rcBits.toNat := by
      change rcBits.toNat % Nat.pow 2 64 = rcBits.toNat; exact Nat.mod_eq_of_lt hRcLt
    rw [hToNat, bv_toNat_ofNat_of_lt (Nat.lt_trans hRcLt (by decide))]
  subst hEqS; subst hRcVal
  refine ⟨s, rc, rfl, hLen, ?_⟩
  let ctx : BodyCtx := ⟨Captured.program, 4, Captured.body_4⟩
  have hInit := ctx.initStateV2_ok_frameV2 rfl keccakRound_admitted hValid rfl
  let base := entryMemoryWithCaller cm
  let expected := stateVal (specKeccakRound s rc)
  let ⟨_, hWp⟩ := keccakRound_exec (p := entryProgForBody Captured.program 4) (stack := [])
    (retDest := none) (retTarget := none) (cm := cm) (base := base) (s := s) (rc := rc)
    rfl rfl rfl rfl rfl hValid.1 (memInCallerScope_entry cm) hLen
  have hRuns : RunsV2 (entryProgForBody Captured.program 4) (fun o => o = .returned ⟨expected, cm⟩)
      (stateV2 (frameV2 4 0 0 (initLocalsLoop Captured.body_4 [stateVal s, u64Val rc] 0 Captured.body_4.locals)) cm base) := by
    refine wpUntilV2_to_runsV2 ⟨_, wpUntilV2_mono (fun _ h => h) (fun _ h => False.elim h) (fun _ h => h) hWp⟩ ?_
    intro st hEq; rw [hEq]
    have hR : refsValidInMem base (.array tyU64 25) expected = true := by
      have h := refsValidInMem_stateVal base (specKeccakRound s rc); rw [state_len_round] at h; exact h
    have hSp : valueAccessSpans base (.array tyU64 25) expected = [] := by
      have h := valueAccessSpans_stateVal base (specKeccakRound s rc); rw [state_len_round] at h; exact h
    exact runsV2_done (evalStepV2_return_entry_any hValid.1 rfl rfl rfl rfl rfl rfl rfl rfl hR
      (by change spansPairwiseDisjoint (valueAccessSpans base (.array tyU64 25) expected) = true; rw [hSp]; rfl)) rfl
  let ⟨_, hExec⟩ := execProgV2_of_runsV2 hInit hRuns
  let ⟨hWf, hBeh, hNdiv, hPost⟩ := spec_and_behaviorV2_of_exec_eq hExec
  exact ⟨hWf, hNdiv, hBeh, hPost _ rfl⟩

private theorem keccakRound_callee_returns {p : Program} {dst : Place} {t : BasicBlockId}
    {stack : List FrameState} {cm : CallerMemory} {base : MemoryState} {s : List UInt64} {rc : UInt64}
    (hB1 : Trusted.MirSemantics.getElem? p.bodies 1 = some Captured.body_1)
    (hB2 : Trusted.MirSemantics.getElem? p.bodies 2 = some Captured.body_2)
    (hB3 : Trusted.MirSemantics.getElem? p.bodies 3 = some Captured.body_3)
    (hB4 : Trusted.MirSemantics.getElem? p.bodies 4 = some Captured.body_4)
    (hVt : p.vtables = [])
    (hCM : validCallerMemory cm = true)
    (hBaseScope : memInCallerScope cm base)
    (hLen : s.length = 25) :
    let expected := stateVal (specKeccakRound s rc)
    ∃ fuel, wpUntilV2 p
      (CalleeReturnsV2 p 4 dst t stack cm (fun r memD => r = expected ∧ memD = base))
      (fun _ => False) (fun _ => False) fuel
      (mkStateV2 (calleeFrameV2 4
        (initLocalsLoop Captured.body_4 [stateVal s, u64Val rc] 0 Captured.body_4.locals) dst t :: stack) cm base) := by
  intro expected
  let ⟨fuel, hWp⟩ := keccakRound_exec (p := p) (stack := stack)
    (retDest := some dst) (retTarget := some t) (cm := cm) (base := base) (s := s) (rc := rc)
    hB1 hB2 hB3 hB4 hVt hCM hBaseScope hLen
  refine ⟨fuel, wpUntilV2_mono ?_ (fun _ h => h) (fun _ h => h) hWp⟩
  intro st hEq; rw [hEq]
  refine ⟨setRetMeta (some dst) (some t) (frameV2 4 3 2
      [.immediate (some expected), .immediate (some (stateVal s)), .immediate (some (u64Val rc)),
       .dead, .dead, .dead, .dead]), Captured.body_4,
    _, .array tyU64 25, expected, base,
    rfl, rfl, rfl, rfl, ?_, hB4, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    refs_stateVal_if base (specKeccakRound s rc) (state_len_round s rc),
    spans_stateVal_if base (specKeccakRound s rc) (state_len_round s rc),
    rfl, rfl⟩
  unfold activeFrameBody; exact hB4

/-! ## Body 5: `keccak::keccak_f` -/

set_option maxRecDepth 4096 in
private theorem keccakF_admitted :
    BodyStaticAdmittedV2 Captured.program Captured.body_5 = true := rfl

set_option maxRecDepth 4096 in
private theorem keccakF_verified (q : Query) (hValid : ValidEntryArgsV2 Captured.body_5 q) :
    ∃ (sPtr : PtrVal) (s0 : List UInt64) (cm1 : CallerMemory),
      q.args = [.ptr sPtr] ∧
      readState q.callerMem sPtr = some s0 ∧
      s0.length = 25 ∧
      WellFormedV2 (entryProgForBody Captured.program 5) q ∧
      returnsExact Captured.program 5 q ⟨.unit, cm1⟩ ∧
      readState cm1 sPtr = some (specKeccakF1600 s0) ∧
      (∀ aid, sPtr.allocId = some aid →
        untouchedOutside q.callerMem cm1 aid
          sPtr.offsetBytes.toNat (sPtr.offsetBytes.toNat + 200)) := by
  have hArgTys : (Captured.body_5.locals.drop 1).take Captured.body_5.argumentCount =
      [.ref .mut (.array tyU64 25)] := rfl
  have hMatch : checkArgsMatchV2 q.args [.ref .mut (.array tyU64 25)] = true := by
    rw [← hArgTys]; exact hValid.2.1
  have hRefs0 : refsValidInMemList (entryMemoryWithCaller q.callerMem) [.ref .mut (.array tyU64 25)] q.args = true := by
    have hR := hValid.2.2.1; rw [hArgTys] at hR; exact hR
  rcases q with ⟨args, cm⟩
  cases args with | nil => cases hMatch | cons a0 r1 =>
  have hP0 := (Bool.and_eq_true _ _).mp hMatch
  cases r1 with | cons _ _ => cases hP0.2 | nil =>
  let ⟨sPtr, hEqP, _⟩ := checkValV2_ref_array_inv hP0.1
  subst hEqP
  have hRefS : refsValidInMem (entryMemoryWithCaller cm) (.ref .mut (.array tyU64 25)) (.ptr sPtr) = true :=
    ((Bool.and_eq_true _ _).mp hRefs0).1
  let ⟨s0, aid, a, hS0Len, hAid, hFind, hLive, hInB, hAl, hMutFn, hReadS, hReadStateFn⟩ :=
    refValid_u64Array_inv (len := 25) rfl hRefS
  have hReadSt0 : readState cm sPtr = some s0 := hReadStateFn rfl
  have hMut : a.mutability = .mut := hMutFn rfl
  let s24 := specKeccakF1600 s0
  have hS24Len : s24.length = 25 := foldl_rc_len s0 hS0Len specKeccakRC
  let ⟨mem1, cm1, hStore24, hIds1, hExt1, hReadSt1, hUntouched⟩ :=
    store_u64Array25_framing hValid.1 hS24Len hAid hFind hLive hMut hInB hAl
  have hCm1Eq : cm1 = ⟨mem1.allocations⟩ :=
    hExt1.symm.trans (extractCallerMemory_of_same_allocIds hValid.1 hIds1)
  refine ⟨sPtr, s0, cm1, rfl, hReadSt0, hS0Len, ?_⟩
  let p := entryProgForBody Captured.program 5
  let ctx : BodyCtx := ⟨Captured.program, 5, Captured.body_5⟩
  have hInit := ctx.initStateV2_ok_frameV2 rfl keccakF_admitted hValid rfl
  let base := entryMemoryWithCaller cm
  let post : TerminalOut → Prop := fun o => o = .returned ⟨.unit, cm1⟩
  let roundState : Nat → List UInt64 := fun k => (specKeccakRC.take k).foldl specKeccakRound s0
  have hRoundLen : ∀ k, (roundState k).length = 25 := fun k => foldl_rc_len s0 hS0Len (specKeccakRC.take k)
  let mkHeadLs : List UInt64 → Nat → Option Val → List LocalSlot := fun ws k u5 =>
    [.immediate (some .unit), .immediate (some (.ptr sPtr)), .immediate (some (stateVal ws)),
     .immediate (some (usizeVal k)), .immediate (some .unit), .immediate u5,
     .dead, .dead, .dead, .dead, .dead, .dead,
     .immediate none, .dead, .immediate none, .dead]
  let Inv : Nat → State → Prop := fun rem st =>
    rem ≤ 24 ∧ ∃ u5, st = stateV2 (frameV2 5 1 0 (mkHeadLs (roundState (24 - rem)) (24 - rem) u5)) cm base
  let Exit : State → Prop := fun st =>
    ∃ u5, st = stateV2 (frameV2 5 1 0 (mkHeadLs s24 24 u5)) cm base
  -- Comparison helper: `k < 24`
  have hLtEval : ∀ k, k ≤ 24 →
      evalBinOp .lt (.scalar ⟨.isize, false, BitVec.ofNat 128 k⟩)
        (.scalar ⟨.isize, false, BitVec.ofNat 128 24⟩) = .ok (.bool (decide (k < 24))) := by
    intro k hk
    rw [(evalBinOp_cmp_eq .isize false (BitVec.ofNat 128 k) (BitVec.ofNat 128 24)).2.2.1]
    have hD1 : decodeScalar ⟨.isize, false, BitVec.ofNat 128 k⟩ = Int.ofNat k := by
      unfold decodeScalar; dsimp only
      rw [toNat_truncateBits, bv_toNat_ofNat_of_lt (Nat.lt_of_le_of_lt hk (by decide))]
      exact congrArg Int.ofNat (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hk (by decide)))
    have hD2 : decodeScalar ⟨.isize, false, BitVec.ofNat 128 24⟩ = Int.ofNat 24 := rfl
    rw [hD1, hD2, decide_int_ofNat_lt]
  -- Loop head comparison + branch step (bb1)
  have hBB1 : ∀ ws k u5, k ≤ 24 →
      let ls14 : List LocalSlot :=
        [.immediate (some .unit), .immediate (some (.ptr sPtr)), .immediate (some (stateVal ws)),
         .immediate (some (usizeVal k)), .immediate (some .unit), .immediate u5,
         .immediate (some (.bool (decide (k < 24)))), .immediate none,
         .dead, .dead, .dead, .dead, .immediate none, .dead, .immediate none, .dead]
      ∃ h0 h1 h2,
        evalStepV2 p (stateV2 (frameV2 5 1 0 (mkHeadLs ws k u5)) cm base) = .step h0 ∧
        evalStepV2 p h0 = .step h1 ∧
        evalStepV2 p h1 = .step h2 ∧
        evalStepV2 p h2 = .step (stateV2 (frameV2 5 1 4 ls14) cm base) ∧
        (k < 24 → evalStepV2 p (stateV2 (frameV2 5 1 4 ls14) cm base) =
          .step (stateV2 (frameV2 5 2 0 (ls14.set 6 (.immediate none))) cm base)) ∧
        (k = 24 → evalStepV2 p (stateV2 (frameV2 5 1 4 ls14) cm base) =
          .step (stateV2 (frameV2 5 5 0 (ls14.set 6 (.immediate none))) cm base)) := by
    intro ws k u5 hk ls14
    have hChkK : checkValV2 (usizeVal k) tyUsize = true :=
      checkValV2_usizeVal (Nat.lt_of_le_of_lt hk (by decide))
    have hS2 : evalStepV2 p (stateV2 (frameV2 5 1 2
        [.immediate (some .unit), .immediate (some (.ptr sPtr)), .immediate (some (stateVal ws)),
         .immediate (some (usizeVal k)), .immediate (some .unit), .immediate u5,
         .immediate none, .immediate none,
         .dead, .dead, .dead, .dead, .immediate none, .dead, .immediate none, .dead]) cm base) =
        .step (stateV2 (frameV2 5 1 3
        [.immediate (some .unit), .immediate (some (.ptr sPtr)), .immediate (some (stateVal ws)),
         .immediate (some (usizeVal k)), .immediate (some .unit), .immediate u5,
         .immediate none, .immediate (some (usizeVal k)),
         .dead, .dead, .dead, .dead, .immediate none, .dead, .immediate none, .dead]) cm base) := by
      unfold evalStepV2
      dsimp only [p, entryProgForBody, Captured.program, Captured.body_5, activeFrameBody,
        Trusted.MirSemantics.getElem?, attachCallers]
      exact evalStatementV2_assign_ok rfl rfl (evalRvalueV2_use_ok rfl rfl)
        (writePlaceDestV2_local_imm_ok hChkK rfl rfl) rfl
    have hS3 : evalStepV2 p (stateV2 (frameV2 5 1 3
        [.immediate (some .unit), .immediate (some (.ptr sPtr)), .immediate (some (stateVal ws)),
         .immediate (some (usizeVal k)), .immediate (some .unit), .immediate u5,
         .immediate none, .immediate (some (usizeVal k)),
         .dead, .dead, .dead, .dead, .immediate none, .dead, .immediate none, .dead]) cm base) =
        .step (stateV2 (frameV2 5 1 4 ls14) cm base) := by
      unfold evalStepV2
      dsimp only [p, entryProgForBody, Captured.program, Captured.body_5, activeFrameBody,
        Trusted.MirSemantics.getElem?, attachCallers]
      exact evalStatementV2_assign_ok rfl rfl (evalRvalueV2_binOp_ok rfl rfl (hLtEval k hk)) rfl rfl
    refine ⟨_, _, _, rfl, rfl, hS2, hS3, ?_, ?_⟩
    · intro hLt
      have hT : decide (k < 24) = true := decide_eq_true hLt
      dsimp only [ls14]; rw [hT]; rfl
    · intro hEq24
      subst hEq24; rfl
  -- Base case: `Inv 0 s → Exit s`
  have hBase : ∀ st, Inv 0 st → Exit st := by
    intro st ⟨_, u5, hSt⟩
    exact ⟨u5, hSt⟩
  -- Step case: `Inv (rem + 1) st → ∃ fStep, wpUntilOkV2 p (fun s' => Inv rem s' ∨ Exit s') post fStep st`
  have hStep : ∀ rem st, Inv (rem + 1) st →
      ∃ fStep, wpUntilOkV2 p (fun s' => Inv rem s' ∨ Exit s') post fStep st := by
    intro rem st ⟨hRemLe, u5, hSt⟩
    subst hSt
    let k := 24 - (rem + 1)
    have hkLt : k < 24 := by omega
    have hk1 : k + 1 = 24 - rem := by omega
    let sk := roundState k
    have hSkLen : sk.length = 25 := hRoundLen k
    let rc := listGetD specKeccakRC k 0
    let sk1 := specKeccakRound sk rc
    have hSk1Eq : sk1 = roundState (24 - rem) := by
      dsimp only [sk1, sk, rc, roundState]; rw [← hk1, foldl_take_succ_rc s0 hkLt]
    have hChkSk : checkValV2 (stateVal sk) (.array tyU64 25) = true := by
      have hC := checkValV2_stateVal sk; rw [hSkLen] at hC; exact hC
    have hChkSk1 : checkValV2 (stateVal sk1) (.array tyU64 25) = true := by
      have hC := checkValV2_stateVal sk1; rw [state_len_round] at hC; exact hC
    have hChkK : checkValV2 (usizeVal k) tyUsize = true := checkValV2_usizeVal (Nat.lt_trans hkLt (by decide))
    have hChkK1 : checkValV2 (usizeVal (k + 1)) tyUsize = true :=
      checkValV2_usizeVal (Nat.lt_trans (Nat.succ_lt_succ hkLt) (by decide))
    have hChkRc : checkValV2 (u64Val rc) tyU64 = true := checkValV2_u64Val rc
    -- bb1 -> bb2
    let ⟨h0, h1, h2, hS0, hS1, hS2, hS3, hSwT, _⟩ := hBB1 sk k u5 (Nat.le_of_lt hkLt)
    -- bb2 snapshots
    let ls23 : List LocalSlot :=
      [.immediate (some .unit), .immediate (some (.ptr sPtr)), .immediate (some (stateVal sk)),
       .immediate (some (usizeVal k)), .immediate (some .unit), .immediate u5,
       .immediate none, .dead, .immediate none, .immediate none, .dead, .dead,
       .immediate none, .dead, .immediate none, .dead]
    let ls24 : List LocalSlot :=
      [.immediate (some .unit), .immediate (some (.ptr sPtr)), .immediate (some (stateVal sk)),
       .immediate (some (usizeVal k)), .immediate (some .unit), .immediate u5,
       .immediate none, .dead, .immediate none, .immediate (some (stateVal sk)), .dead, .dead,
       .immediate none, .dead, .immediate none, .dead]
    let ls26 : List LocalSlot :=
      [.immediate (some .unit), .immediate (some (.ptr sPtr)), .immediate (some (stateVal sk)),
       .immediate (some (usizeVal k)), .immediate (some .unit), .immediate u5,
       .immediate none, .dead, .immediate none, .immediate (some (stateVal sk)), .immediate none, .immediate none,
       .immediate none, .dead, .immediate none, .dead]
    let ls27 : List LocalSlot :=
      [.immediate (some .unit), .immediate (some (.ptr sPtr)), .immediate (some (stateVal sk)),
       .immediate (some (usizeVal k)), .immediate (some .unit), .immediate u5,
       .immediate none, .dead, .immediate none, .immediate (some (stateVal sk)), .immediate none, .immediate (some (usizeVal k)),
       .immediate none, .dead, .immediate none, .dead]
    let ls27After : List LocalSlot :=
      [.immediate (some .unit), .immediate (some (.ptr sPtr)), .immediate (some (stateVal sk)),
       .immediate (some (usizeVal k)), .immediate (some .unit), .immediate u5,
       .immediate none, .dead, .immediate none, .immediate (some (stateVal sk)), .immediate none, .immediate none,
       .immediate none, .dead, .immediate none, .dead]
    let ls30 : List LocalSlot :=
      [.immediate (some .unit), .immediate (some (.ptr sPtr)), .immediate (some (stateVal sk)),
       .immediate (some (usizeVal k)), .immediate (some .unit), .immediate u5,
       .immediate none, .dead, .immediate none, .immediate (some (stateVal sk)), .immediate (some (u64Val rc)), .immediate none,
       .immediate none, .dead, .immediate none, .dead]
    let ls31 : List LocalSlot :=
      [.immediate (some .unit), .immediate (some (.ptr sPtr)), .immediate (some (stateVal sk)),
       .immediate (some (usizeVal k)), .immediate (some .unit), .immediate u5,
       .immediate none, .dead, .immediate none, .immediate (some (stateVal sk)), .immediate (some (u64Val rc)), .dead,
       .immediate none, .dead, .immediate none, .dead]
    let ls31After : List LocalSlot :=
      [.immediate (some .unit), .immediate (some (.ptr sPtr)), .immediate (some (stateVal sk)),
       .immediate (some (usizeVal k)), .immediate (some .unit), .immediate u5,
       .immediate none, .dead, .immediate none, .immediate none, .immediate none, .dead,
       .immediate none, .dead, .immediate none, .dead]
    let ls40 : List LocalSlot :=
      [.immediate (some .unit), .immediate (some (.ptr sPtr)), .immediate (some (stateVal sk)),
       .immediate (some (usizeVal k)), .immediate (some .unit), .immediate u5,
       .immediate none, .dead, .immediate (some (stateVal sk1)), .immediate none, .immediate none, .dead,
       .immediate none, .dead, .immediate none, .dead]
    let ls42 : List LocalSlot :=
      [.immediate (some .unit), .immediate (some (.ptr sPtr)), .immediate (some (stateVal sk)),
       .immediate (some (usizeVal k)), .immediate (some .unit), .immediate u5,
       .immediate none, .dead, .immediate (some (stateVal sk1)), .dead, .dead, .dead,
       .immediate none, .dead, .immediate none, .dead]
    let ls43 : List LocalSlot :=
      [.immediate (some .unit), .immediate (some (.ptr sPtr)), .immediate (some (stateVal sk1)),
       .immediate (some (usizeVal k)), .immediate (some .unit), .immediate u5,
       .immediate none, .dead, .immediate none, .dead, .dead, .dead,
       .immediate none, .dead, .immediate none, .dead]
    let ls44 : List LocalSlot :=
      [.immediate (some .unit), .immediate (some (.ptr sPtr)), .immediate (some (stateVal sk1)),
       .immediate (some (usizeVal k)), .immediate (some .unit), .immediate u5,
       .immediate none, .dead, .dead, .dead, .dead, .dead,
       .immediate none, .dead, .immediate none, .dead]
    let ls45 : List LocalSlot :=
      [.immediate (some .unit), .immediate (some (.ptr sPtr)), .immediate (some (stateVal sk1)),
       .immediate (some (usizeVal (k + 1))), .immediate (some .unit), .immediate u5,
       .immediate none, .dead, .dead, .dead, .dead, .dead,
       .immediate none, .dead, .immediate none, .dead]
    -- bb4 stmts
    have h42 : evalStepV2 p (stateV2 (frameV2 5 4 2 ls42) cm base) =
        .step (stateV2 (frameV2 5 4 3 ls43) cm base) := by
      unfold evalStepV2
      dsimp only [p, entryProgForBody, Captured.program, Captured.body_5, activeFrameBody,
        Trusted.MirSemantics.getElem?, attachCallers]
      exact evalStatementV2_assign_ok rfl rfl (evalRvalueV2_use_ok rfl rfl)
        (writePlaceDestV2_local_imm_ok hChkSk1 rfl rfl) rfl
    have hAddEval : evalBinOp .add (.scalar ⟨.isize, false, BitVec.ofNat 128 k⟩)
        (.scalar ⟨.isize, false, BitVec.ofNat 128 1⟩) = .ok (usizeVal (k + 1)) := by
      have hKL : (BitVec.ofNat 128 k).toNat < intWidthModulus .isize := by
        rw [bv_toNat_ofNat_of_lt (Nat.lt_trans hkLt (by decide))]; exact Nat.lt_trans hkLt (by decide)
      have h1L : (BitVec.ofNat 128 1).toNat < intWidthModulus .isize := by decide
      rw [evalBinOp_add_unsigned_eq .isize hKL h1L, bv_toNat_ofNat_of_lt (Nat.lt_trans hkLt (by decide))]
      have h1Nat : (BitVec.ofNat 128 1).toNat = 1 := rfl
      rw [h1Nat]
      have hMod : Nat.mod (k + 1) (intWidthModulus .isize) = k + 1 :=
        Nat.mod_eq_of_lt (by have : intWidthModulus .isize = Nat.pow 2 64 := rfl; rw [this]; exact Nat.lt_of_le_of_lt hkLt (by decide))
      rw [hMod]; rfl
    have h44 : evalStepV2 p (stateV2 (frameV2 5 4 4 ls44) cm base) =
        .step (stateV2 (frameV2 5 4 5 ls45) cm base) := by
      unfold evalStepV2
      dsimp only [p, entryProgForBody, Captured.program, Captured.body_5, activeFrameBody,
        Trusted.MirSemantics.getElem?, attachCallers]
      exact evalStatementV2_assign_ok rfl rfl (evalRvalueV2_binOp_ok rfl rfl hAddEval)
        (writePlaceDestV2_local_imm_ok hChkK1 rfl rfl) rfl
    have hFrom40 : wpUntilOkV2 p (fun s' => Inv rem s' ∨ Exit s') post 8
        (stateV2 (frameV2 5 4 0 ls40) cm base) := by
      refine wpUntilV2_step_eq rfl (wpUntilV2_step_eq rfl (wpUntilV2_step_eq h42
        (wpUntilV2_step_eq rfl (wpUntilV2_step_eq h44 (wpUntilV2_step_eq rfl
        (wpUntilV2_step_eq rfl (wpUntilV2_step_eq rfl (wpUntilV2_stop (Or.inl ?_)))))))))
      exact ⟨by omega, some .unit, by rw [← hSk1Eq, ← hk1]⟩
    -- bb3 call 4 (`keccak_round`)
    have hRefsRound : refsValidInMemList base [.array tyU64 25, tyU64] [stateVal sk, u64Val rc] = true := by
      dsimp only [refsValidInMemList]; rw [← hSkLen, refsValidInMem_stateVal]; rfl
    have hSpansRound : spansPairwiseDisjoint (valueAccessSpansList base [.array tyU64 25, tyU64] [stateVal sk, u64Val rc]) = true := by
      change spansPairwiseDisjoint (refAccessSpans (.array tyU64 25) (stateVal sk) ++ []) = true
      rw [← hSkLen, refAccessSpans_stateVal]; rfl
    have hCall4 : evalStepV2 p (mkStateV2 [frameV2 5 3 1 ls31] cm base) =
        .step (mkStateV2 [calleeFrameV2 4
          (initLocalsLoop Captured.body_4 [stateVal sk, u64Val rc] 0 Captured.body_4.locals) ⟨8, []⟩ 4,
          frameV2 5 3 1 ls31After] cm base) :=
      evalStepV2_call_ok (p := p) (caller := frameV2 5 3 1 ls31) (rest := []) (cm := cm)
        (mem := base) (mem1 := base) (body := Captured.body_5) (calleeBody := Captured.body_4)
        (dstTy := .array tyU64 25) (retTy := .array tyU64 25)
        (typedArgs := [(.array tyU64 25, stateVal sk), (tyU64, u64Val rc)])
        (locals1 := ls31After) (dslot := .immediate none)
        rfl rfl rfl rfl rfl (fun _ h => by cases h) rfl rfl rfl rfl rfl keccakRound_call_admitted rfl rfl rfl rfl
        (fun h => by cases h) rfl
        (by change (checkValV2 (stateVal sk) (.array tyU64 25) && (checkValV2 (u64Val rc) tyU64 && true)) = true; rw [hChkSk, hChkRc]; rfl)
        hRefsRound hSpansRound
    have hSum4 := keccakRound_callee_returns (p := p) (dst := ⟨8, []⟩) (t := 4)
      (stack := [frameV2 5 3 1 ls31After]) (cm := cm) (base := base) (s := sk) (rc := rc)
      rfl rfl rfl rfl rfl hValid.1 (memInCallerScope_entry cm) hSkLen
    have hFrom30 : ∃ f, wpUntilOkV2 p (fun s' => Inv rem s' ∨ Exit s') post f
        (stateV2 (frameV2 5 3 0 ls30) cm base) := by
      have hFrom31 : ∃ f, wpUntilOkV2 p (fun s' => Inv rem s' ∨ Exit s') post f
          (stateV2 (frameV2 5 3 1 ls31) cm base) := by
        refine wpUntilV2_call (p := p) hCall4 rfl rfl rfl rfl rfl rfl
          (let ⟨f, hf⟩ := hSum4; ⟨f, wpUntilV2_mono (fun _ h => h) (fun _ h => False.elim h) (fun _ h => h) hf⟩) ?_
        intro r memD ⟨hR, hM⟩; rw [hR, hM]
        exact ⟨ls40, base, writePlaceV2_imm_ok hChkSk1 rfl rfl, 8, hFrom40⟩
      let ⟨f31, h31⟩ := hFrom31
      exact ⟨f31 + 1, wpUntilV2_step_eq rfl h31⟩
    -- bb2 call 0 (`keccak_rc`)
    have hCall0 : evalStepV2 p (mkStateV2 [frameV2 5 2 7 ls27] cm base) =
        .step (mkStateV2 [calleeFrameV2 0
          (initLocalsLoop Captured.body_0 [usizeVal k] 0 Captured.body_0.locals) ⟨10, []⟩ 3,
          frameV2 5 2 7 ls27After] cm base) :=
      evalStepV2_call_ok (p := p) (caller := frameV2 5 2 7 ls27) (rest := []) (cm := cm)
        (mem := base) (mem1 := base) (body := Captured.body_5) (calleeBody := Captured.body_0)
        (dstTy := tyU64) (retTy := tyU64)
        (typedArgs := [(tyUsize, usizeVal k)])
        (locals1 := ls27After) (dslot := .immediate none)
        rfl rfl rfl rfl rfl (fun _ h => by cases h) rfl rfl rfl rfl rfl keccakRc_call_admitted rfl rfl rfl rfl
        (fun h => by cases h) rfl
        (by change (checkValV2 (usizeVal k) tyUsize && true) = true; rw [hChkK]; rfl)
        rfl rfl
    have hK128 : (BitVec.ofNat 128 k).toNat = k := bv_toNat_ofNat_of_lt (Nat.lt_trans hkLt (by decide))
    have hSum0 := keccakRc_callee_returns (p := p) (dst := ⟨10, []⟩) (t := 3)
      (stack := [frameV2 5 2 7 ls27After]) (cm := cm) (base := base) (rBits := BitVec.ofNat 128 k)
      rfl (by rw [hK128]; exact Nat.lt_trans hkLt (by decide))
    rw [hK128] at hSum0
    have hFrom27 : ∃ f, wpUntilOkV2 p (fun s' => Inv rem s' ∨ Exit s') post f
        (stateV2 (frameV2 5 2 7 ls27) cm base) := by
      refine wpUntilV2_call (p := p) hCall0 rfl rfl rfl rfl rfl rfl
        (let ⟨f, hf⟩ := hSum0; ⟨f, wpUntilV2_mono (fun _ h => h) (fun _ h => False.elim h) (fun _ h => h) hf⟩) ?_
      intro r memD ⟨hR, hM⟩; rw [hR, hM]
      let ⟨f30, h30⟩ := hFrom30
      exact ⟨ls30, base, writePlaceV2_imm_ok hChkRc rfl rfl, f30, h30⟩
    let ⟨f27, h27⟩ := hFrom27
    have h23 : evalStepV2 p (stateV2 (frameV2 5 2 3 ls23) cm base) =
        .step (stateV2 (frameV2 5 2 4 ls24) cm base) := by
      unfold evalStepV2
      dsimp only [p, entryProgForBody, Captured.program, Captured.body_5, activeFrameBody,
        Trusted.MirSemantics.getElem?, attachCallers]
      exact evalStatementV2_assign_ok rfl rfl (evalRvalueV2_use_ok rfl rfl)
        (writePlaceDestV2_local_imm_ok hChkSk rfl rfl) rfl
    have h26 : evalStepV2 p (stateV2 (frameV2 5 2 6 ls26) cm base) =
        .step (stateV2 (frameV2 5 2 7 ls27) cm base) := by
      unfold evalStepV2
      dsimp only [p, entryProgForBody, Captured.program, Captured.body_5, activeFrameBody,
        Trusted.MirSemantics.getElem?, attachCallers]
      exact evalStatementV2_assign_ok rfl rfl (evalRvalueV2_use_ok rfl rfl)
        (writePlaceDestV2_local_imm_ok hChkK rfl rfl) rfl
    exact ⟨f27 + 12,
      wpUntilV2_step_eq hS0 (wpUntilV2_step_eq hS1 (wpUntilV2_step_eq hS2 (wpUntilV2_step_eq hS3
        (wpUntilV2_step_eq (hSwT hkLt) (wpUntilV2_step_eq rfl (wpUntilV2_step_eq rfl
        (wpUntilV2_step_eq rfl (wpUntilV2_step_eq h23 (wpUntilV2_step_eq rfl
        (wpUntilV2_step_eq rfl (wpUntilV2_step_eq h26 h27)))))))))))⟩
  -- Exit case: `Exit st → RunsV2 p post st`
  have hExit : ∀ st, Exit st → RunsV2 p post st := by
    intro st ⟨u5, hSt⟩
    subst hSt
    let ⟨h0, h1, h2, hS0, hS1, hS2, hS3, _, hSwF⟩ := hBB1 s24 24 u5 (Nat.le_refl 24)
    have hChkS24 : checkValV2 (stateVal s24) (.array tyU64 25) = true := by
      have hC := checkValV2_stateVal s24; rw [hS24Len] at hC; exact hC
    let ls57 : List LocalSlot :=
      [.immediate (some .unit), .immediate (some (.ptr sPtr)), .immediate (some (stateVal s24)),
       .immediate (some (usizeVal 24)), .dead, .immediate u5,
       .dead, .dead, .dead, .dead, .dead, .dead,
       .immediate none, .dead, .immediate none, .immediate none]
    let ls58 : List LocalSlot :=
      [.immediate (some .unit), .immediate (some (.ptr sPtr)), .immediate (some (stateVal s24)),
       .immediate (some (usizeVal 24)), .dead, .immediate u5,
       .dead, .dead, .dead, .dead, .dead, .dead,
       .immediate none, .dead, .immediate none, .immediate (some (stateVal s24))]
    let ls59 : List LocalSlot :=
      [.immediate (some .unit), .immediate (some (.ptr sPtr)), .immediate (some (stateVal s24)),
       .immediate (some (usizeVal 24)), .dead, .immediate u5,
       .dead, .dead, .dead, .dead, .dead, .dead,
       .immediate none, .dead, .immediate none, .immediate none]
    have h57 : evalStepV2 p (stateV2 (frameV2 5 5 7 ls57) cm base) =
        .step (stateV2 (frameV2 5 5 8 ls58) cm base) := by
      unfold evalStepV2
      dsimp only [p, entryProgForBody, Captured.program, Captured.body_5, activeFrameBody,
        Trusted.MirSemantics.getElem?, attachCallers]
      exact evalStatementV2_assign_ok rfl rfl (evalRvalueV2_use_ok rfl rfl)
        (writePlaceDestV2_local_imm_ok hChkS24 rfl rfl) rfl
    have h58 : evalStepV2 p (stateV2 (frameV2 5 5 8 ls58) cm base) =
        .step (stateV2 (frameV2 5 5 9 ls59) cm mem1) := by
      unfold evalStepV2
      dsimp only [p, entryProgForBody, Captured.program, Captured.body_5, activeFrameBody,
        Trusted.MirSemantics.getElem?, attachCallers]
      exact evalStatementV2_assign_ok rfl rfl (evalRvalueV2_use_ok rfl rfl)
        (Proof.Common.writePlaceDestV2_deref_ok hChkS24 hAid hFind hLive hMut hStore24)
        (by unfold checkAssignCopyHazardV2 destCopySpanV2; dsimp only; rw [hAid]; rfl)
    have hRet : evalStepV2 p (stateV2 (frameV2 5 5 13
        [.immediate (some .unit), .immediate (some (.ptr sPtr)), .dead, .dead, .dead, .immediate u5,
         .dead, .dead, .dead, .dead, .dead, .dead, .immediate none, .dead, .immediate none, .dead]) cm mem1) =
        .done (.returned ⟨.unit, cm1⟩) :=
      evalStepV2_return_unit_mem hValid.1 hIds1 hCm1Eq rfl rfl rfl rfl rfl rfl rfl rfl
    exact wpUntilV2_to_runsV2 ⟨19,
      wpUntilV2_step_eq hS0 (wpUntilV2_step_eq hS1 (wpUntilV2_step_eq hS2 (wpUntilV2_step_eq hS3
      (wpUntilV2_step_eq (hSwF rfl) (wpUntilV2_step_eq rfl (wpUntilV2_step_eq rfl
      (wpUntilV2_step_eq rfl (wpUntilV2_step_eq rfl (wpUntilV2_step_eq rfl
      (wpUntilV2_step_eq rfl (wpUntilV2_step_eq rfl (wpUntilV2_step_eq h57
      (wpUntilV2_step_eq h58 (wpUntilV2_step_eq rfl (wpUntilV2_step_eq rfl
      (wpUntilV2_step_eq rfl (wpUntilV2_step_eq rfl (wpUntilV2_done_eq hRet rfl))))))))))))))))))⟩
      (fun _ h => False.elim h)
  -- Entry prefix bb0 -> Inv 24
  have hChkS0 : checkValV2 (stateVal s0) (.array tyU64 25) = true := by
    have hC := checkValV2_stateVal s0; rw [hS0Len] at hC; exact hC
  have h01 : evalStepV2 p (stateV2 (frameV2 5 0 1
      [.immediate (some .unit), .immediate (some (.ptr sPtr)), .immediate none, .dead, .dead,
       .immediate (some .unit), .dead, .dead, .dead, .dead, .dead, .dead,
       .immediate none, .dead, .immediate none, .dead]) cm base) =
      .step (stateV2 (frameV2 5 0 2
      [.immediate (some .unit), .immediate (some (.ptr sPtr)), .immediate (some (stateVal s0)), .dead, .dead,
       .immediate (some .unit), .dead, .dead, .dead, .dead, .dead, .dead,
       .immediate none, .dead, .immediate none, .dead]) cm base) := by
    have hOp01 : evalOperandToSlotV2 Captured.body_5.locals
        [.immediate (some .unit), .immediate (some (.ptr sPtr)), .immediate none, .dead, .dead,
         .immediate (some .unit), .dead, .dead, .dead, .dead, .dead, .dead,
         .immediate none, .dead, .immediate none, .dead] base (.copy ⟨1, [.deref]⟩) =
        .ok (.array tyU64 25, some (stateVal s0),
          [.immediate (some .unit), .immediate (some (.ptr sPtr)), .immediate none, .dead, .dead,
           .immediate (some .unit), .dead, .dead, .dead, .dead, .dead, .dead,
           .immediate none, .dead, .immediate none, .dead], base) := by
      unfold evalOperandToSlotV2 readPlaceV2
      dsimp only [Captured.body_5, Trusted.MirSemantics.getElem?, isUnsizedTy]
      have hReadOk : readMemPtrV2 base (.array tyU64 25) sPtr = .ok (stateVal s0) := hReadS
      unfold readMemPtrV2 at hReadOk
      dsimp only [isUnsizedTy, layoutOfTyV2, layoutOfArrayV2, layoutOfTy, intLayout, tyU64] at hReadOk
      rw [hAid] at hReadOk ⊢
      dsimp only at hReadOk ⊢
      cases hLd : loadIndirectV2 base (.array tyU64 25) ⟨aid, sPtr.offsetBytes.toNat⟩ with
      | error k => rw [hLd] at hReadOk; cases hReadOk
      | ok ov =>
        rw [hLd] at hReadOk
        cases ov with
        | none => cases hReadOk
        | some v => cases hReadOk; rfl
    unfold evalStepV2
    dsimp only [p, entryProgForBody, Captured.program, Captured.body_5, activeFrameBody,
      Trusted.MirSemantics.getElem?, attachCallers]
    exact evalStatementV2_assign_ok rfl rfl (evalRvalueV2_use_ok hOp01 rfl)
      (writePlaceDestV2_local_imm_ok hChkS0 rfl rfl)
      (by unfold checkAssignCopyHazardV2 srcPlaceCopySpanV2; dsimp only [Captured.body_5, Trusted.MirSemantics.getElem?]; rw [hAid]; rfl)
  have hLoopRuns : RunsV2 p post (stateV2 (frameV2 5 1 0 (mkHeadLs s0 0 (some .unit))) cm base) :=
    wpUntilV2_to_runsV2 (wpLoopV2_countdown hBase hStep 24 _ ⟨Nat.le_refl 24, some .unit, rfl⟩) hExit
  have hInitLs : initLocalsLoop Captured.body_5 [.ptr sPtr] 0 Captured.body_5.locals =
      [.immediate (some .unit), .immediate (some (.ptr sPtr)), .dead, .dead, .dead,
       .immediate (some .unit), .dead, .dead, .dead, .dead, .dead, .dead,
       .immediate none, .dead, .immediate none, .dead] := rfl
  have hRuns : RunsV2 p post
      (stateV2 (frameV2 5 0 0 (initLocalsLoop Captured.body_5 [.ptr sPtr] 0 Captured.body_5.locals)) cm base) := by
    rw [hInitLs]
    exact wpUntilV2_to_runsV2
      ⟨6, wpUntilV2_step_eq rfl (wpUntilV2_step_eq h01 (wpUntilV2_step_eq rfl
        (wpUntilV2_step_eq rfl (wpUntilV2_step_eq rfl (wpUntilV2_step_eq rfl (wpUntilV2_stop rfl))))))⟩
      (fun _ h => by subst h; exact hLoopRuns)
  let ⟨_, hExec⟩ := execProgV2_of_runsV2 hInit hRuns
  let ⟨hWf, hBeh, hNdiv, hPost⟩ := spec_and_behaviorV2_of_exec_eq hExec
  refine ⟨hWf, ⟨hNdiv, hBeh, hPost _ rfl⟩, hReadSt1, ?_⟩
  intro aid' hAid'
  rw [hAid] at hAid'; cases hAid'
  exact hUntouched

/-! ## Top-Level Unit Verification Theorem -/

set_option maxRecDepth 4096 in
private theorem program_no_unsafe_call : programHasUnsafeCallV2 Captured.program = false := rfl

private theorem program_unique_ids : bodiesHaveUniqueIdentities Captured.program.bodies = true := rfl

private theorem keccakRc_wf : ∀ q, ValidEntryArgsV2 Captured.body_0 q →
    WellFormedV2 (entryProgForBody Captured.program 0) q := fun q hV => by
  rcases keccakRc_verified q hV with ⟨_, _, hWf, _⟩; exact hWf

private theorem theta_wf : ∀ q, ValidEntryArgsV2 Captured.body_1 q →
    WellFormedV2 (entryProgForBody Captured.program 1) q := fun q hV => by
  rcases theta_verified q hV with ⟨_, _, _, hWf, _⟩; exact hWf

private theorem rhoPi_wf : ∀ q, ValidEntryArgsV2 Captured.body_2 q →
    WellFormedV2 (entryProgForBody Captured.program 2) q := fun q hV => by
  rcases rhoPi_verified q hV with ⟨_, _, _, hWf, _⟩; exact hWf

private theorem chiIota_wf : ∀ q, ValidEntryArgsV2 Captured.body_3 q →
    WellFormedV2 (entryProgForBody Captured.program 3) q := fun q hV => by
  rcases chiIota_verified q hV with ⟨_, _, _, _, hWf, _⟩; exact hWf

private theorem keccakRound_wf : ∀ q, ValidEntryArgsV2 Captured.body_4 q →
    WellFormedV2 (entryProgForBody Captured.program 4) q := fun q hV => by
  rcases keccakRound_verified q hV with ⟨_, _, _, _, hWf, _⟩; exact hWf

private theorem keccakF_wf : ∀ q, ValidEntryArgsV2 Captured.body_5 q →
    WellFormedV2 (entryProgForBody Captured.program 5) q := fun q hV => by
  rcases keccakF_verified q hV with ⟨_, _, _, _, _, _, hWf, _, _, _⟩; exact hWf

public theorem verify : Expected.claim := by
  unfold Expected.claim UnitTheoremV2 ProgramVerifiedV2 BodyVerifiedWithCallSafetyV2
  rw [program_no_unsafe_call]
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl, program_unique_ids, ?_, ?_⟩
  · intro defId body hGet
    cases defId with
    | zero =>
      have hEq : body = Captured.body_0 := Option.some.inj hGet.symm; subst hEq
      exact bodyVerifiedV2_of_wf hGet keccakRc_admitted keccakRc_wf
    | succ d1 => cases d1 with
    | zero =>
      have hEq : body = Captured.body_1 := Option.some.inj hGet.symm; subst hEq
      exact bodyVerifiedV2_of_wf hGet theta_admitted theta_wf
    | succ d2 => cases d2 with
    | zero =>
      have hEq : body = Captured.body_2 := Option.some.inj hGet.symm; subst hEq
      exact bodyVerifiedV2_of_wf hGet rhoPi_admitted rhoPi_wf
    | succ d3 => cases d3 with
    | zero =>
      have hEq : body = Captured.body_3 := Option.some.inj hGet.symm; subst hEq
      exact bodyVerifiedV2_of_wf hGet chiIota_admitted chiIota_wf
    | succ d4 => cases d4 with
    | zero =>
      have hEq : body = Captured.body_4 := Option.some.inj hGet.symm; subst hEq
      exact bodyVerifiedV2_of_wf hGet keccakRound_admitted keccakRound_wf
    | succ d5 => cases d5 with
    | zero =>
      have hEq : body = Captured.body_5 := Option.some.inj hGet.symm; subst hEq
      exact bodyVerifiedV2_of_wf hGet keccakF_admitted keccakF_wf
    | succ _ =>
      change none = some body at hGet
      cases hGet
  · refine ⟨⟨0, Captured.body_0, rfl, rfl, fun q hV => ?_⟩,
            ⟨1, Captured.body_1, rfl, rfl, fun q hV => ?_⟩,
            ⟨2, Captured.body_2, rfl, rfl, fun q hV => ?_⟩,
            ⟨3, Captured.body_3, rfl, rfl, fun q hV => ?_⟩,
            ⟨4, Captured.body_4, rfl, rfl, fun q hV => ?_⟩,
            ⟨5, Captured.body_5, rfl, rfl, fun q hV => ?_⟩⟩
    · rcases keccakRc_verified q hV with ⟨r, hA, _, hRet⟩; exact ⟨r, hA, hRet⟩
    · rcases theta_verified q hV with ⟨s, hA, hL, _, hRet⟩; exact ⟨s, hA, hL, hRet⟩
    · rcases rhoPi_verified q hV with ⟨s, hA, hL, _, hRet⟩; exact ⟨s, hA, hL, hRet⟩
    · rcases chiIota_verified q hV with ⟨b, rc, hA, hL, _, hRet⟩; exact ⟨b, rc, hA, hL, hRet⟩
    · rcases keccakRound_verified q hV with ⟨s, rc, hA, hL, _, hRet⟩; exact ⟨s, rc, hA, hL, hRet⟩
    · rcases keccakF_verified q hV with ⟨sp, s0, cm1, hA, hR0, hL, _, hRet, hR1, hUnt⟩
      exact ⟨sp, s0, cm1, hA, hR0, hL, hRet, hR1, hUnt⟩

end Proof

end
