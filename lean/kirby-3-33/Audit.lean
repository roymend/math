import Kirby333
import Lean.Util.CollectAxioms

/-!
Check declarations by source module, including private helper lemmas.
This file is a build check. It is never imported by the proofs.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`Kirby333).isPrefixOf name then
      modules := modules + 1
      for c in data.constants do
        for ax in ← Lean.collectAxioms c.name do
          unless allowed.contains ax do
            throwError "{c.name} in {name} depends on {ax}"
        count := count + 1
  if count == 0 then throwError "No declarations found"
  logInfo m!"Checked {count} declarations across {modules} modules."

#check Kirby333.counterexample
#check Kirby333.stable_genus
#check Kirby333.eleven_twelve
#check Kirby333.negative
#check Kirby333.stable
#print axioms Kirby333.negative
#print axioms Kirby333.eleven_twelve
#print axioms Kirby333.unbounded
#print axioms Kirby333.sandwich
#print axioms Kirby333.stable
#print axioms Kirby333.counterexample
#print axioms Kirby333.stable_genus
