import HostTlsRelease
import HostTlsExamples
import HostReadyInputs

/-! Check order and signs, alternate well-formed literals and changes to
    the byte-slice examples. Also test each signature and clause. -/
open Makoto.S1 Schema Raw Full Goal ExampleGoals HostLive HostLive.Samples StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192

private def declarations (p : Schema.Program) : IO Unit := do
  let some groups := p.examples.mapM (transcript p) | failCase "missing transcript"
  unless groups.map List.length == List.replicate 10 2 &&
      groups.flatten.all (fun r => decide (r.1 = .example)) do failCase "declaration inventory"

private def changed (p : Schema.Program) (es : List Schema.Example) : IO Unit := do
  let q := {p with examples := es}
  declarations q
  if TlsExamples.verify q then failCase "changed TLS example"

private def sliceEdits (p : Schema.Program) (i : Nat) (e : Schema.Example) : IO Nat := do
  let index := if i < 6 then 0 else 2
  let some (a : ExampleArg) := e.args[index]? | failCase "byte slice"
  let .Array [b] := a.before.kind | failCase "single byte"
  let other := {a.before with kind := .Array [{b with kind := .Int "66"}]}
  changed p (p.examples.set i {e with args := e.args.set index {a with before := other}})
  if i ≥ 6 then return 1
  let [x,y] := e.args | failCase "credential arguments"
  let some out := y.after | failCase "mutable output"
  unless TlsExamples.read out == some (.bytes []) do failCase "empty slice"
  for z in [{y with after := some other},{y with before := other,after := some other}] do
    changed p (p.examples.set i {e with args := [x,z]})
  return 3

private def exampleChecks (p : Schema.Program) : IO Unit := do
  declarations p
  let mut slices := 0
  for (e,i) in p.examples.zipIdx do
    let some other := p.examples[if i % 2 == 0 then i + 1 else i - 1]? | failCase "example pair"
    changed p (p.examples.set i {e with positive := !e.positive})
    changed p (p.examples.set i {e with outcome := other.outcome})
    let some out := e.outcome | failCase "missing outcome"
    changed p (p.examples.set i {e with outcome := some {out with ty := .Int .I32}})
    if 4 ≤ i && i < 8 then
      if Scalar.check p e then failCase "unhandled slice"
      slices := slices + (← sliceEdits p i e)
    else
      unless Scalar.check p e do failCase "scalar declaration"
  let a::b::tail := p.examples | failCase "first pair"
  changed p (b::a::tail)
  let some out := a.outcome | failCase "scalar outcome"
  let bogus := {p with lemmas := [⟨a.name,[],[],[],[],[],none,false,a.span⟩]}
  let more := {p with specFns := [⟨a.name,[],[],out.ty,[],[],out,false,false,false,a.span⟩]}
  if [bogus,more,{p with examples := tail},{p with examples := a::p.examples}].any TlsExamples.verify then
    failCase "unexpected external declarations"
  IO.println s!"TLS 20 example rows, rejected 10 signs, 10 outcomes, 10 types, {slices} slice edits, order and 4 inventory edits"

private def reject (p : Schema.Program) (i : Nat) (f : Func) : IO Unit := do
  if TlsCover.verify {p with fns := p.fns.set i f} then
    failCase s!"accepted edited declaration at {i}"

private def calls (c : Clause) : List Clause :=
  let invoke := {c.prop with kind := .Call 0 []}
  [{c with prop := invoke},
   {c with prop := {c.prop with kind := .Old invoke}},
   {c with prop := {c.prop with kind := .Binary .And c.prop invoke}}]

private def bodyChecks (p : Schema.Program) : IO Unit := do
  unless TlsCover.verify p do failCase "TLS body table"
  let some (g : Func) := p.fns[7]? | failCase "upgrade"
  let [post] := g.ensures | failCase "upgrade clause"
  let edits := [{p with entry := none}, {p with entry := some 7}, {p with fns := p.fns ++ [g]}]
  if edits.any TlsCover.verify then failCase "wrong entry or extra body"
  let mut tables := edits.length
  let mut clauses := 0
  for i in [5,6,7,8,9] do
    let some (f : Func) := p.fns[i]? | failCase "missing function"
    let changes := [
      {f with body := none},
      {f with name := {f.name with name := "renamed"}},
      {f with name := {f.name with modName := "changed"}},
      {f with mayDiverge := true},
      {f with intrinsic := some (.Heap .VecTryReserve)},
      {f with ret := .Bool},
      {f with params := ⟨1,.Value⟩::f.params},
      {f with requires := [post]},
      {f with ensures := post::f.ensures}]
    for alt in changes do reject p i alt
    tables := tables + changes.length
    for (param,j) in f.params.zipIdx do
      let some (d : LocalDecl) := f.locals[j]? | failCase "missing local"
      reject p i {f with locals := f.locals.set j {d with ty := .Bool}}
      reject p i {f with params := f.params.set j {param with localId := j+1}}
      let mode := if param.mode = .Value then ParamMode.Ref else .Value
      reject p i {f with params := f.params.set j {param with mode}}
      tables := tables + 3
    for (c,j) in f.ensures.zipIdx do
      for alt in calls c do
        reject p i {f with ensures := f.ensures.set j alt}
        clauses := clauses + 1
  IO.println s!"TLS 5 body signatures, rejected {tables} table edits and {clauses} spec call edits"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected TLS"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless TlsCalls.verifyBytes bs && !TlsCalls.verifyBytes (bs ++ [0]) do failCase "TLS declaration certificate"
  let some p := WindowRows.decode bs | failCase "TLS decode"
  exampleChecks p
  bodyChecks p
