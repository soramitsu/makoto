import Lean.CoreM
import Lean.Util.CollectAxioms
import Lean.Data.Json
import Saniwa.Screen
import Saniwa.Wire

namespace Saniwa
open Lean

inductive Verdict where
  | accepted (axioms : Array Name)
  | rejected (reason : String)
  | inconclusive (reason : String)
deriving Inhabited

def Verdict.json : Verdict → Json
  | .accepted axs => Json.mkObj [("verdict", "accepted"), ("axioms", toJson (axs.map toString))]
  | .rejected r => Json.mkObj [("verdict", "rejected"), ("reason", r)]
  | .inconclusive r => Json.mkObj [("verdict", "inconclusive"), ("reason", r)]

private def kernelFailure : Kernel.Exception → Verdict
  | .deterministicTimeout => .inconclusive "kernel interrupt-check ceiling exhausted"
  | .deepRecursion => .inconclusive "kernel stack exhausted"
  | .excessiveMemory => .inconclusive "kernel memory exhausted"
  | .interrupted => .inconclusive "kernel interrupted"
  | _ => .rejected "kernel refused declaration"

/-- The effectful read inside the worker makes the admission depend on work
    performed on that thread. In particular, constructing an eager pure Task
    result on the caller would spend its thread-local interrupt counter. -/
def admit (env : Environment) (decl : Declaration) (ceiling : USize) :
    IO (Except Verdict Environment) := do
  let input ← IO.mkRef (env, decl)
  let action : BaseIO (Except Kernel.Exception Environment) := do
    let (base, d) ← input.get
    return base.addDeclCore ceiling d none (doCheck := true)
  let task ← action.asTask Task.Priority.dedicated
  return task.get.mapError kernelFailure

def goalName (i : Nat) := Name.str `MakotoPkg.Goals ("G" ++ toString i)

def goalShape (env : Environment) (n : Name) : Bool :=
  match env.toKernelEnv.find? n with
  | some (.defnInfo d) => d.safety == .safe && d.levelParams.isEmpty && d.type == .sort .zero
  | _ => false

def replay (env : Environment) (n : Nat) (p : Payload) : IO Verdict := do
  let goal := goalName n
  unless goalShape env goal do return .rejected "selected goal must be a closed definition of Prop"
  if let .error why := screen env (p.refs.push goal) then return .rejected why
  -- The native 4.30 projection checker narrows its Nat index to unsigned.
  -- Compare the original wire integer with the actual constructor metadata,
  -- so an out-of-range index can never wrap onto a different field.
  for (typeName, field) in p.projections do
    let some (.inductInfo ind) := env.toKernelEnv.find? typeName | return .rejected "invalid projection type"
    let [ctor] := ind.ctors | return .rejected "invalid projection type"
    let some (.ctorInfo c) := env.toKernelEnv.find? ctor | return .rejected "missing projection constructor"
    unless field < c.numFields do return .rejected "invalid projection field"
  let ceiling := (min 200000000 (2000000000 / (p.decls.size + 1))).toUSize
  let mut checked := env
  for d in p.decls do
    match ← admit checked d ceiling with
    | .error v => return v
    | .ok newEnv => checked := newEnv
  let finalName := `_saniwa.goal
  let final := Declaration.thmDecl { name := finalName, levelParams := [], type := mkConst goal,
                                     value := p.proof, all := [finalName] }
  match ← admit checked final ceiling with
  | .error v => return v
  | .ok finalEnv =>
    let ax ← (collectAxioms (m := CoreM) finalName).toIO'
      { fileName := "<replay>", fileMap := default } { env := finalEnv }
    unless ax.all admittedAxiom do return .rejected "unadmitted logical assumption in final theorem"
    return .accepted (ax.qsort fun a b => a.toString < b.toString)

end Saniwa
