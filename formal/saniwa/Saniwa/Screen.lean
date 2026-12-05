import Lean.Environment
import Lean.Util.ForEachExpr

namespace Saniwa
open Lean

def admittedAxiom (name : Name) : Bool :=
  name == `propext || name == `Quot.sound || name == `Classical.choice

/-- Include the implicit structure reference in a projection. Lean's ordinary
    constant fold only visits its argument. Traverse each shared expression once. -/
private def exprRefs (e : Expr) (pending : Array Name) : Array Name :=
  runST fun world => do
    let refs : ST.Ref world (Array Name) ← ST.mkRef pending
    e.forEach (ω := world) fun node => do
      match node with
      | .const n _ | .proj n _ _ => refs.modify (·.push n)
      | _ => pure ()
    refs.get

private def inspect (info : ConstantInfo) (pending : Array Name) : Except String (Array Name) := do
  if info.isUnsafe || info.isPartial then
    throw "non-safe or non-total declaration in base dependency closure"
  let pending := exprRefs info.type pending
  match info with
  | .axiomInfo v =>
    unless admittedAxiom v.name do throw "unadmitted logical assumption in base dependency closure"
    return pending
  | .defnInfo v => return exprRefs v.value pending
  | .thmInfo v => return exprRefs v.value pending
  | .opaqueInfo v => return exprRefs v.value pending
  | .quotInfo _ => return pending
  | .inductInfo v => return (pending ++ v.all.toArray) ++ v.ctors.toArray
  | .ctorInfo v => return pending.push v.induct
  | .recInfo v =>
    return v.rules.foldl (fun refs r => exprRefs r.rhs (refs.push r.ctor)) (pending ++ v.all.toArray)

/-- Check the union of the roots' closures as one worklist. "Visited" only
    means expanded: no positive permission is returned until the worklist,
    including every edge out of all reachable cycles, has been exhausted. -/
partial def screenWith (lookup : Name → Option ConstantInfo) (roots : Array Name) : Except String Unit := do
  let mut pending := roots
  let mut visited : NameHashSet := {}
  repeat
    let some n := pending.back? | break
    pending := pending.pop
    if visited.contains n then continue
    visited := visited.insert n
    if n == `Lean.reduceBool || n == `Lean.reduceNat then
      throw "native kernel reduction hook in base dependency closure"
    let some info := lookup n | throw "reference missing from frozen base"
    pending ← inspect info pending

/-- Use only the immutable private kernel environment during replay. -/
def screen (env : Environment) (roots : Array Name) : Except String Unit :=
  screenWith env.toKernelEnv.find? roots

end Saniwa
