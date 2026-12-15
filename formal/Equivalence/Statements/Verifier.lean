import Equivalence.Statements.Keccak
import Equivalence.Proof.Verifier.Digits
import Equivalence.Proof.Verifier.Digest
import Equivalence.Proof.Verifier.Fors

open Aeneas Aeneas.Std leansphincs leanSphincs
namespace Equivalence

/-- For all fixed-size inputs, decoding the key and verifying succeeds in the Aeneas
    semantics and returns exactly the Rust result corresponding to upstream verification. -/
theorem verifier
    (key : Buf 40#usize) (msg : Message) (sig : Signature) :
    (do
      let vk ← verify.VerifyingKey.from_bytes key
      verify.VerifyingKey.verify vk msg sig) ⦃ result =>
        result = outcome (run (Spec.verify (bytes key.val) (bytes msg.val) (bytes sig.val))) ⦄ := by
  have hk := keccak256
  exact verifyBytes (digest hk) (fors hk) (layer hk (wots hk (digits hk))) key msg sig

end Equivalence
