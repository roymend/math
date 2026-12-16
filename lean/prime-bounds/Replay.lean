import Lean.CoreM
import Lean.Replay

/-!
# Optional kernel replay of the reported declarations

Run with the stock Lean executable and the build's LEAN_PATH. The only
imports of this program are Lean itself. It reads the stored declarations
and recursively follows the dependencies of every name in the audit files.
The kernel starts with an empty environment. See also LeanChecker.lean and
Lean/Replay.lean in the pinned Lean distribution.
-/
open Lean
namespace PrimeReplay

abbrev Entries := Std.HashMap Name ConstantInfo

/-- Load all parts, up to the private one which includes proof terms. -/
def readObject (m : Name) : IO (Array Import × Array ConstantInfo) := do
  let o ← findOLean m
  let mut paths := #[o]
  let s := OLeanLevel.server.adjustFileName o
  if ← s.pathExists then
    paths := paths.push s
    let p := OLeanLevel.private.adjustFileName o
    unless ← p.pathExists do
      throw <| IO.userError s!"Missing private declarations in {m}"
    paths := paths.push p
  let parts ← readModuleDataParts paths
  let some (first, _) := parts[0]? | throw <| IO.userError s!"Empty object for {m}"
  let some (last, _) := parts.back? | throw <| IO.userError s!"Empty object for {m}"
  return (first.imports, last.constants)

/-- Read object files as data, without running their initializers. -/
partial def gather (todo : List Name) (seen : Std.HashSet Name := {})
    (data : Entries := {}) : IO Entries := do
  let m :: ms := todo | return data
  if seen.contains m then return ← gather ms seen data
  let (imports, decls) ← readObject m
  let mut queue := ms
  for i in imports do queue := i.module :: queue
  let mut next := data
  for d in decls do next := next.insert d.name d
  let seen := seen.insert m
  if seen.size % 5000 == 0 then IO.println s!"Read {seen.size} modules"
  gather queue seen next

/-- Check the signatures against Lean's own initialization modules. -/
def checkAxiom (ci : ConstantInfo) : IO Unit := do
  let n := ci.name
  let m ← match n with
    | `propext => pure `Init.Core
    | `Classical.choice | `Quot.sound => pure `Init.Prelude
    | _ => throw <| IO.userError s!"Unexpected axiom {n}"
  let (_, decls) ← readObject m
  let some (.axiomInfo a) := decls.find? (·.name == n)
    | throw <| IO.userError s!"Missing standard axiom {n}"
  unless ci.type == a.type && ci.levelParams == a.levelParams do
    throw <| IO.userError s!"Wrong type for {n}"
  IO.println s!"Standard axiom {n}"

/-- Retain complete inductive blocks as well as constants used in types and values. -/
partial def select (data : Entries) (todo : List Name) (chosen : Entries := {}) : IO Entries := do
  let n :: ns := todo | return chosen
  if chosen.contains n then return ← select data ns chosen
  let some ci := data[n]? | throw <| IO.userError s!"Missing declaration {n}"
  if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Unexpected declaration {n}"
  let mut queue := ns
  for k in ci.getUsedConstantsAsSet do queue := k :: queue
  match ci with
  | .inductInfo i => queue := i.all ++ i.ctors ++ queue
  | .ctorInfo c => queue := c.induct :: queue
  | .recInfo r => queue := r.all ++ queue
  | .quotInfo _ => queue := `Eq :: queue
  | .axiomInfo _ => checkAxiom ci
  | _ => pure ()
  let chosen := chosen.insert n ci
  if chosen.size % 50000 == 0 then IO.println s!"Selected {chosen.size} declarations"
  select data queue chosen

def targets (src : String) : IO (List Name) := do
  let text ← IO.FS.readFile src
  let mut names := []
  for line in text.splitOn "\n" do
    if line.startsWith "#print axioms " then
      names := (line.dropPrefix "#print axioms ").trimAscii.toString.toName :: names
  if names.isEmpty then throw <| IO.userError s!"No axiom reports in {src}"
  return names

def run (mods : List String) : IO Unit := do
  if mods.isEmpty then throw <| IO.userError "Supply one or more audit modules."
  initSearchPath (← findSysroot)
  let mut roots := []
  for m in mods do roots := (← targets (m.replace "." "/" ++ ".lean")) ++ roots
  let data ← gather (mods.map String.toName)
  IO.println s!"Read {data.size} declarations"
  let chosen ← select data roots
  IO.println s!"Replaying {chosen.size} declarations from the empty environment"
  let env ← (← mkEmptyEnvironment 0).toKernelEnv.replay chosen
  for n in roots do
    let some ci := env.find? n | throw <| IO.userError s!"No replayed declaration for {n}"
    let some c := chosen[n]? | throw <| IO.userError s!"No proof for {n}"
    unless ci.type == c.type && ci.levelParams == c.levelParams do
      throw <| IO.userError s!"Replayed type mismatch for {n}"
  IO.println s!"Kernel replay passed for {roots.length} declarations and their dependencies"

end PrimeReplay

def main (args : List String) : IO Unit := PrimeReplay.run args
