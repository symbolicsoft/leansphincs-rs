import Equivalence

/-!
Check transitive axiom dependencies across the entire local library, including the
Aeneas translation and auxiliary results outside the two headline proofs.
-/

/-- info: 'Equivalence.verifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Equivalence.verifier

/-- info: 'Equivalence.keccak256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Equivalence.keccak256

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for h : i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]
    unless mod == `Generated || mod.getRoot == `Equivalence do continue
    for decl in env.header.moduleData[i]!.constNames do
      for ax in ← collectAxioms decl do
        unless allowed.contains ax do
          throwError m!"{mod} declaration {decl} depends on unexpected axiom {ax}"
