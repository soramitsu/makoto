import Saniwa.Admission
import Lean.Util.Path

/-! Conformance cases for dependencies visible only in the private kernel
    objects. Fixture construction uses checked admission throughout. -/
open Lean Saniwa

private def addFixture (env : Environment) (d : Declaration) : IO Environment := do
  match ← admit env d 200000000 with
  | .error v => throw (IO.userError ("could not construct test fixture: " ++ v.json.compress))
  | .ok env => return env

private def require (b : Bool) (msg : String) : IO Unit :=
  unless b do throw (IO.userError msg)

private def hidden (body : Expr) : Expr :=
  .letE `h (mkConst `True) (mkConst `Screen.hiddenTheorem) body false

private def expectClosureRefused (env : Environment) (name : Name) : IO Unit :=
  require (screen env #[name] matches .error "unadmitted logical assumption in base dependency closure")
    ("unexpected closure verdict at " ++ name.toString)

private def checkAdmissionLimits (env : Environment) : IO Unit := do
  let ty := mkConst `True
  let mut proof := mkConst `True.intro
  for _ in [0:500] do proof := .letE `x ty (mkConst `True.intro) proof false
  let d := Declaration.thmDecl { name := `Screen.budget, type := ty, value := proof, levelParams := [] }
  for _ in [0:2] do
    match ← admit env d 1 with
    | .error (.inconclusive "kernel interrupt-check ceiling exhausted") => pure ()
    | _ => throw (IO.userError "kernel exhaustion was not inconclusive")
    match ← admit env d 200000000 with
    | .ok _ => pure ()
    | _ => throw (IO.userError "fresh worker could not admit proof")

private def expectNonSafeRefused (lookup : Name → Option ConstantInfo) (name : Name) : IO Unit :=
  require (screenWith lookup #[name] matches .error "non-safe or non-total declaration in base dependency closure")
    ("unsafe or partial base dependency was permitted at " ++ name.toString)

/-- A2 §6 step 4: every reachable base declaration for which `ConstantInfo.isUnsafe` or
    `ConstantInfo.isPartial` holds is refused — definitions, opaque declarations, inductive
    types, constructors and recursors — and so is every constant that depends on one. -/
private def checkUnsafeAndPartial (env : Environment) : IO Unit := do
  let nat := mkConst `Nat
  let zero := mkConst `Nat.zero
  let env ← addFixture env <| .defnDecl {
    name := `Screen.unsafeDef, type := nat, value := zero,
    hints := .opaque, safety := .unsafe, levelParams := [] }
  let env ← addFixture env <| .defnDecl {
    name := `Screen.partialDef, type := nat, value := zero,
    hints := .opaque, safety := .partial, levelParams := [] }
  let env ← addFixture env <| .opaqueDecl {
    name := `Screen.unsafeOpaque, type := nat, value := zero, isUnsafe := true, levelParams := [] }
  let env ← addFixture env <| .inductDecl [] 0 [{
    name := `Screen.UnsafeCarrier, type := mkSort (.succ .zero),
    ctors := [{ name := `Screen.UnsafeCarrier.mk, type := mkConst `Screen.UnsafeCarrier }]
  }] true
  let flagged := #[`Screen.unsafeDef, `Screen.partialDef, `Screen.unsafeOpaque,
    `Screen.UnsafeCarrier, `Screen.UnsafeCarrier.mk, `Screen.UnsafeCarrier.rec]
  for n in flagged do
    let some c := env.toKernelEnv.find? n | throw (IO.userError ("missing fixture " ++ n.toString))
    require (c.isUnsafe || c.isPartial) ("fixture is neither unsafe nor partial: " ++ n.toString)
    expectNonSafeRefused env.toKernelEnv.find? n
  -- The kernel refuses to admit a safe declaration that names an unsafe or partial
  -- constant, so a safe dependant is substituted at lookup, as for the recursor rule.
  for n in flagged do
    let dependant := ConstantInfo.defnInfo {
      name := `Screen.dependant, levelParams := [], type := mkConst `True,
      value := .letE `h nat (mkConst n) (mkConst `True.intro) false,
      hints := .abbrev, safety := .safe, all := [`Screen.dependant] }
    let lookup := fun m => if m == `Screen.dependant then some dependant else env.toKernelEnv.find? m
    expectNonSafeRefused lookup `Screen.dependant

def main (args : List String) : IO Unit := do
  let [kernel, toolLib] := args | throw (IO.userError "expected kernel and tool library paths")
  searchPathRef.set [kernel, toolLib]
  let env ← importModules #[{ module := `Init }] {} (trustLevel := 0) (plugins := #[])
    (loadExts := false) (level := .private)
  let prop := mkSort .zero
  let env ← addFixture env <| .thmDecl {
    name := `Screen.hiddenTheorem, type := mkConst `True,
    levelParams := [], value := mkConst `Lean.trustCompiler }
  let env ← addFixture env <| .opaqueDecl {
    name := `Screen.hiddenOpaque, type := mkConst `True,
    levelParams := [], value := mkConst `Screen.hiddenTheorem, isUnsafe := false }
  let ind := `Screen.Carrier
  let ctor := `Screen.Carrier.mk
  let env ← addFixture env <| .inductDecl [] 0 [{
    name := ind, type := mkSort (.succ .zero),
    ctors := [{ name := ctor, type := .forallE `x (hidden (mkConst `True)) (mkConst ind) .default }]
  }] false
  let goal := goalName 1
  let env ← addFixture env <| .defnDecl {
    name := goal, type := prop, value := hidden (mkConst `True),
    hints := .abbrev, safety := .safe, levelParams := [] }
  for n in [`Screen.hiddenTheorem, `Screen.hiddenOpaque, ind, ctor, `Screen.Carrier.rec, goal] do
    expectClosureRefused env n
  for n in [`Lean.reduceBool, `Lean.reduceNat] do
    require (screen env #[n] matches .error "native kernel reduction hook in base dependency closure")
      "native kernel hook was permitted"
  require (screen env #[`Nat.rec, `Nat, `Nat.succ] matches .ok ()) "clean constructor cycle refused"
  require (screen env #[`Absent] matches .error "reference missing from frozen base") "missing base constant"

  -- A kernel-generated rule normally shares its dependencies with its
  -- inductive. Isolate the rule edge by substituting a test-only record *at
  -- lookup*, without admitting it to any environment.
  let some (.recInfo natRec) := env.toKernelEnv.find? `Nat.rec | throw (IO.userError "missing Nat.rec")
  let modified := ConstantInfo.recInfo { natRec with
    rules := natRec.rules.map fun r => { r with rhs := hidden r.rhs } }
  let lookup := fun n => if n == `Nat.rec then some modified else env.toKernelEnv.find? n
  require (screenWith lookup #[`Nat.rec] matches .error "unadmitted logical assumption in base dependency closure")
    "recursor RHS dependency was omitted"

  let .rejected "unadmitted logical assumption in base dependency closure" ←
    replay env 1 { refs := #[], decls := #[], proof := mkConst `True.intro }
    | throw (IO.userError "selected goal was omitted from pre-admission screen")
  let env ← addFixture env <| .defnDecl {
    name := goalName 2, type := prop, value := mkConst `True,
    hints := .abbrev, safety := .safe, levelParams := [] }
  -- Exercise the wire-to-screen connection for both external reference tags.
  for (leaf, rows, proof) in [
      ("hiddenTheorem", r#"[["c",2,[]]]"#, 0),
      ("Carrier", r#"[["n","0"],["j",2,0,0]]"#, 1)] do
    let names ← IO.ofExcept <| Json.parse ("[[\"a\"],[\"s\",0,\"Screen\"],[\"s\",1,\"" ++ leaf ++ "\"]]")
    let exprs ← IO.ofExcept (Json.parse rows)
    let obj := Json.mkObj [
      ("base", "b"), ("goal", Json.mkObj [("id", "g"), ("digest", "d")]),
      ("evidence", toJson 1), ("profile", "saniwa/0.1"), ("names", names), ("levels", .arr #[]),
      ("exprs", exprs), ("decls", .arr #[]), ("proof", toJson proof)]
    let payload ← IO.ofExcept (decode obj "b" "g" "d")
    let .rejected "unadmitted logical assumption in base dependency closure" ← replay env 2 payload
      | throw (IO.userError "external wire reference escaped the pre-admission screen")
  let hugeProjection ← IO.ofExcept <| Json.parse r#"{"evidence":1,"profile":"saniwa/0.1","base":"b","goal":{"id":"g","digest":"d"},"names":[["a"],["s",0,"True"],["s",1,"intro"],["s",0,"And"],["s",3,"intro"]],"exprs":[["c",1,[]],["c",2,[]],["c",4,[]],["a",2,0],["a",3,0],["a",4,1],["a",5,1],["j",3,4294967296,6]],"levels":[],"decls":[],"proof":7}"#
  let payload ← IO.ofExcept (decode hugeProjection "b" "g" "d")
  let .rejected "invalid projection field" ← replay env 2 payload
    | throw (IO.userError "native field index narrowed before bounds were checked")
  checkAdmissionLimits env
  checkUnsafeAndPartial env
