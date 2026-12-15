import Equivalence.Proof.Keccak.Permutation
import Equivalence.Proof.Keccak.Sponge
import Equivalence.Proof.Keccak.Squeeze
import Equivalence.Proof.Keccak.Xor

open Aeneas Aeneas.Std leansphincs leanSphincs
namespace Equivalence

theorem keccak256 : KeccakCorrect := hash_sponge xorCorrect permutation squeeze

end Equivalence
