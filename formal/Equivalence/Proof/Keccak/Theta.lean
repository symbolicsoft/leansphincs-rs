import Equivalence.Proof.Keccak.Lane

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

open leanSphincs.Model leanSphincs.Keccak leansphincs.keccak

def col (s : KeccakState) (x : Nat) :=
  lane s x ^^^ lane s (x+5) ^^^ lane s (x+10) ^^^ lane s (x+15) ^^^ lane s (x+20)

def theta (s : KeccakState) (i : Nat) :=
  lane s i ^^^ col s ((i+4)%5) ^^^ rot (col s ((i+1)%5)) 1

theorem pi_bijective : Function.Bijective (fun i : Fin 25 =>
    (⟨keccakPi i,by unfold keccakPi; omega⟩ : Fin 25)) := by
  constructor
  · unfold Function.Injective
    decide +kernel
  · unfold Function.Surjective
    decide +kernel

theorem placed (f : Nat → UInt64) (xs : List Nat) (s : KeccakState) (i : Nat)
    (hi : i < 25) (hm : i ∈ xs) (hb : ∀ j ∈ xs, j < 25) :
    lane (xs.foldl (fun a j => a.setIfInBounds (keccakPi j) (f j)) s) (keccakPi i) = f i := by
  have hp : keccakPi i < 25 := by unfold keccakPi; omega
  induction xs using List.reverseRecOn with
  | nil => simp at hm
  | append_singleton xs j ih =>
    have hj := hb j (by simp)
    have hpi : keccakPi j = keccakPi i ↔ j = i := by
      refine ⟨fun e => ?_,by rintro rfl; rfl⟩
      exact congrArg Fin.val (pi_bijective.1 (a₁ := ⟨j,hj⟩) (a₂ := ⟨i,hi⟩) (Fin.ext e))
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    by_cases h : j = i
    · subst j
      simp [lane,Array.getD,hp]
    · have h' := ih (by simpa [Ne.symm h] using hm) (by intro k hk; exact hb k (by simp [hk]))
      simpa [lane,Array.getD,hp,hpi,h] using h'

theorem linear_at (s : KeccakState) (i : Nat) (hi : i < 25) :
    lane (linear s) (keccakPi i) = rot (theta s i) (keccakRho.getD i 0) := by
  unfold linear
  dsimp only
  rw [placed _ _ _ _ hi (by simpa) (by simp)]
  simp [theta,col,lane,Array.getD,hi,Nat.mod_lt _ (by decide : 0 < 5)]

theorem linear_ext (s t : KeccakState)
    (h : ∀ i : Nat, i < 25 → lane t (keccakPi i) = rot (theta s i) (keccakRho.getD i 0)) :
    t = linear s := by
  apply lanes_ext
  intro j hj
  obtain ⟨i,hi⟩ := pi_bijective.2 ⟨j,hj⟩
  have he : keccakPi i = j := congrArg Fin.val hi
  rw [← he, h i i.isLt, linear_at _ _ i.isLt]

end Equivalence
