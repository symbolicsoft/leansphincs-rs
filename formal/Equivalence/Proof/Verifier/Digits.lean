import Equivalence.Proof.Verifier.Endian
import Equivalence.Proof.Verifier.Wots

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

open leansphincs.hash
def nibbles (xs : Spec.Bytes) :=
  (List.range 40).map fun i => Spec.toNat xs / 2^(256 - 4*(i+1)) % 16

theorem extractDigits (h : Hash) (xs : Spec.Bytes) (hl : xs.length = 32)
    (he : bytes h.val = xs.take 20) :
    core.array.from_fn 40#usize
      verify.digits_from_hash.closure.Insts.CoreOpsFunctionFnMutTupleUsizeUsize h ⦃ ds =>
      ds.val.map UScalar.val = nibbles xs ⦄ := by
  apply arrayFrom
  · simp [nibbles]
  intro j hj
  have hi : j.val < 40 := by simpa [nibbles] using hj
  have hb : j.val / 2 < h.val.length := by simp; omega
  have hbyte := congrArg (fun ys => ys[j.val/2]?) he
  have hval : (nibbles xs)[j.val] = h.val[j.val/2].val / 2^(4-4*(j.val%2)) % 16 := by
    simp [nibbles, nibble xs hl j.val hi]
    simp [bytes, show j.val / 2 < 20 by omega, hl] at hbyte
    rw [← hbyte, asByte]
  simp only [verify.digits_from_hash.closure.Insts.CoreOpsFunctionFnMutTupleUsizeUsize.call_mut]
  step*

theorem digits (hk : KeccakCorrect) : DigitsCorrect := by
  intro pos m counter
  unfold KeccakCorrect at hk
  unfold verify.digits hash.Position.adrs verify.digits_from_hash params.T
  step
  step with Equivalence.adrs
  iterate 4 step
  step with hk as ⟨h, hh⟩
  simp_all [hash.ENCODING, bytes]
  step with extractDigits h _ (keccak_len _) hh as ⟨x,hx⟩
  step as ⟨s,hs⟩
  subst s
  step with sum x.to_slice _ (by simpa using hx : x.to_slice.val.map UScalar.val = _)
  · simp [nibbles]
  · intro i hi
    simp [nibbles]
    omega
  split <;> simp_all [Spec.digits, Spec.ENCODING, Spec.T, Spec.V, nibbles]

end Equivalence
