import HostTypedSpecContracts

open Makoto.S1 Raw.Full Raw.Full.Goal WindowsMeaning.Specifications
set_option autoImplicit false
set_option maxRecDepth 65536

private def casesOf : List String :=
  ["codec","crypto","divrem","echo","files","fill","gate","ledger","mask","octet",
    "pair","search","tls","transfer","workspace"]

private def fail {α : Type} (why : String) : IO α :=
  throw (IO.userError ("specification carrier " ++ why))

private def controls (p : Schema.Program) (r : WindowsMeaning.Table) : IO Unit := do
  let some f := p.fns[5]? | fail "field function"
  let some c := f.ensures[0]? | fail "ensures"
  let s := c.prop.span
  let one : Schema.Spec := ⟨.Int "1",.MathInt,s⟩
  let param : Schema.Spec := ⟨.Local 3,.Struct 0,s⟩
  let read : Schema.Spec := ⟨.Field param 0,.Int .Usize,s⟩
  let yes := infer p r 64 (after f)
  unless yes read && yes one do fail "field control"
  let bad : List Schema.Spec := [
    ⟨.Field param 2,.Int .Usize,s⟩,⟨.Field param 0,.Int .I64,s⟩,
    ⟨.Bound 0,.MathInt,s⟩,⟨.Local 120,.Struct 0,s⟩,
    ⟨.Int "00",.MathInt,s⟩,⟨.Int "x",.MathInt,s⟩,
    ⟨.Binary .Div one one,.MathInt,s⟩,⟨.Binary .Add one read,.MathInt,s⟩,
    ⟨.SeqIndex one one,.MathInt,s⟩,⟨.Machine .AddWrap .U8 [one,one],.Int .U8,s⟩,
    ⟨.Call 0 [one],.MathInt,s⟩,⟨.Call 0 [one,one],.MathInt,s⟩,⟨.Call 99 [],.MathInt,s⟩,
    ⟨.Not one,.Bool,s⟩,⟨.Coerce param,.Struct 0,s⟩]
  if bad.any yes || infer p r 0 (after f) one || infer p r 1 (after f) read ||
      infer p r 64 (before f) ⟨.Result,f.ret,s⟩ then fail "malformed expression"
  let some d := f.locals[3]? | fail "parameter"
  let changed := {f with locals := f.locals.set 3 {d with ghost := true}}
  if infer p r 64 (after changed) read then fail "ghost argument"
  let some g := p.fns[17]? | fail "option function"
  let some q := g.ensures[0]? | fail "option clause"
  let .Match a [left,right] := q.prop.kind | fail "match shape"
  let ⟨.Some (some b),expr⟩ := left | fail "Some"
  let wrong : Schema.SpecArm := ⟨.Some (some {b with ty := .Bool}),expr⟩
  for arms in [[left],[right],[right,left],[left,left],[wrong,right]] do
    if infer p r 64 (after g) {q.prop with kind := .Match a arms} then fail "branches"

def main (args : List String) : IO Unit := do
  let [inputs] := args | fail "inputs"
  let mut bodies := 0
  let mut entries := 0
  let mut exits := 0
  let mut strict := 0
  for name in casesOf do
    let bs := (← IO.FS.readBinFile (System.FilePath.mk inputs / (name ++ ".json"))).data.toList
    let ids := if name == "echo" then [10] else []
    let some (p,r) := WindowsMeaning.Specifications.check bs ids | fail name
    unless p.package == name do fail "package"
    for f in p.fns do
      if f.body.isSome then
        bodies := bodies + 1
        entries := entries + f.requires.length
        exits := exits + f.ensures.length
        strict := strict + ((f.requires ++ f.ensures).filter
          fun c => WindowsMeaning.Refinements.ordinary c.prop).length
    if name == "echo" then controls p r
    if name == "gate" && (WindowsMeaning.Specifications.check bs.dropLast ids).isSome then
      fail "truncated input"
    IO.println s!"{name} checked expression carriers"
    (← IO.getStdout).flush
  unless bodies == 74 && entries == 13 && exits == 72 && strict == 80 do fail "coverage"
  IO.println "Checked 74 bodies, 13 input and 72 output clauses, 80 ordinary and 5 refined."
