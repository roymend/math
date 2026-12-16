import Lean.CoreM
import Lean.Replay

/-!
# Fresh kernel replay for one proof or the local library

The compiled environment supplies data. Only the empty kernel environment
is used to start the check. All selected declarations are replayed with
their referenced constants, including proof bodies and inductive families.
This file is a command-line inspection tool and no proof module imports it.
-/

open Lean

private def project (m : Name) : Bool :=
  m == `Full || (`TensorFrontier).isPrefixOf m

private def localRoots (env : Environment) : IO (List Name) := do
  let mut roots := []
  let mut skipped := 0
  for i in [0:env.header.moduleNames.size] do
    unless project env.header.moduleNames[i]! do continue
    for n in env.header.moduleData[i]!.constNames do
      let some owner := env.getModuleIdxFor? n | throw <| IO.userError s!"Unknown owner of {n}"
      unless owner.toNat == i do continue
      let some c := env.find? n | throw <| IO.userError s!"Unknown declaration {n}"
      if c.isUnsafe || c.isPartial then
        -- These are the compiler's nonlogical companions for recursive functions.
        unless c.isPartial && c.isDefinition && (n matches .str _ "_unsafe_rec") do
          throw <| IO.userError s!"Unexpected unsafe or partial declaration {n}"
        skipped := skipped + 1
      else
        roots := n :: roots
  IO.println s!"Local roots: {roots.length} logical declarations. Skipped {skipped} generated _unsafe_rec companions."
  return roots

private def checkNames (env : Environment) (names : List String) : IO (List Name) := do
  if names.isEmpty then return (← localRoots env)
  names.mapM fun s => do
    let n := s.toName
    let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"Unknown declaration {s}"
    unless project env.header.moduleNames[idx.toNat]! do
      throw <| IO.userError s!"Expected a declaration in a local module: {s}"
    IO.println s!"Checking {n}"
    return n

private def collect (env : Environment) (roots : List Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut todo := roots
  let mut seen : Std.HashMap Name ConstantInfo := {}
  repeat
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    let some ci := env.find? n | throw <| IO.userError s!"Unknown dependency {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Invalid logical dependency {n}"
    if ci.isAxiom then
      unless #[`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected axiom {n}"
      IO.println s!"Axiom: {n}"
    seen := seen.insert n ci
    for ref in ci.getUsedConstantsAsSet do
      unless seen.contains ref do todo := ref :: todo
    match ci with
    | .inductInfo i => todo := i.all ++ todo
    | .quotInfo _ => todo := `Eq :: todo
    | _ => pure ()
  return seen

def main (args : List String) : IO Unit := do
  let mod :: names := args |
    throw <| IO.userError "Usage: lake env lean --run tools/CheckProof.lean MODULE [NAME ...]"
  let module := mod.toName
  unless module == `AuditMathlib || project module do
    throw <| IO.userError "Use a project module."
  initSearchPath (← findSysroot)
  let source ← importModules #[{module}] {}
  let roots ← checkNames source names
  if roots.isEmpty then throw <| IO.userError "No local declarations to check"
  let deps ← collect source roots
  IO.println s!"Replaying {deps.size} declarations from the empty environment."
  (← IO.getStdout).flush
  let checked ← (← mkEmptyEnvironment).toKernelEnv.replay deps
  for (n, ci) in deps do
    let some result := checked.find? n | throw <| IO.userError s!"Missing replayed declaration {n}"
    unless result.type == ci.type && result.levelParams == ci.levelParams &&
        result.value? (allowOpaque := true) == ci.value? (allowOpaque := true) do
      throw <| IO.userError s!"Changed type or value for {n}"
  IO.println s!"Passed fresh replay of {roots.length} roots and their dependencies."
