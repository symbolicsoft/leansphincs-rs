import Equivalence.Proof.Bridge

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

open leanSphincs.Model leanSphincs.Keccak leansphincs.keccak

abbrev Lanes := Aeneas.Std.Array U64 25#usize
abbrev Block := Buf 136#usize

abbrev word (x : U64) := UInt64.ofBitVec x.bv

def state (s : Lanes) : KeccakState :=
  Vector.ofFn fun i => word (s.val[i.val]'(by simp))

theorem state_lane (s : Lanes) (i : Nat) (hi : i < 25) :
    lane (state s) i = word (s.val[i]'(by simpa)) := by
  simp [state, lane, Array.getD, hi]

def mix (s : KeccakState) (block : Spec.Bytes) : KeccakState :=
  Vector.ofFn fun i => if i.val < 17 then lane s i ^^^ littleEndianLane block i else lane s i

def PermutationCorrect : Prop := ∀ s : Lanes, keccak_f s ⦃ t => state t = keccakF1600 (state s) ⦄
def XorCorrect : Prop := ∀ (s : Lanes) (b : Block),
  xor_block s b ⦃ t => state t = mix (state s) (bytes b.val) ⦄

def output (s : KeccakState) := digestBytes #v[lane s 0, lane s 1, lane s 2, lane s 3]
def SqueezeCorrect : Prop := ∀ (s : Lanes) (out : Slice U8), out.length ≤ 32 →
  squeeze_block s out ⦃ buf => bytes buf.val = (output (state s)).take out.length ∧ buf.length = out.length ⦄

def absorbAll (s : KeccakState) (xs : Spec.Bytes) :=
  run (absorbWith queryPermutation padFirst (xs.length / rate) s xs)

theorem perm (s : KeccakState) : run (queryPermutation s) = keccakF1600 s := by
  rfl

theorem full (s : KeccakState) (xs : Spec.Bytes) (h : xs.length = 136) (ys : Spec.Bytes) :
    absorbAll s (xs ++ ys) = absorbAll (keccakF1600 (mix s xs)) ys := by
  unfold absorbAll
  rw [List.length_append, h, rate, Nat.add_comm 136, Nat.add_div_right _ (by decide : 0 < 136),
    absorbWith, run_bind, absorbBlockWith, perm]
  simp [mix, rate, ← h]

theorem last (s : KeccakState) (xs : Spec.Bytes) (h : xs.length < 136) :
    absorbAll s xs = keccakF1600 (mix s (padBlock padFirst xs)) := by
  unfold absorbAll
  rw [rate, Nat.div_eq_of_lt h, absorbWith, absorbBlockWith, perm]
  rfl

def pending (b : Block) (n : Usize) := bytes (b.val.take n.val)
def process (s : Lanes) (b : Block) (n : Usize) (xs : Spec.Bytes) :=
  absorbAll (state s) (pending b n ++ xs)

theorem hash_run (xs : Spec.Bytes) :
    run (Spec.keccak256 xs) = output (absorbAll (Vector.replicate 25 0) xs) := by
  simp [Spec.keccak256, keccak256With, output, absorbAll]

end Equivalence
