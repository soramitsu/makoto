import HostFilesExamples
import HostReadyInputs

/-! Check representative changes to the two example declarations.
    Distinguish false questions from different true declarations. -/
open Makoto.S1 Schema Raw Full Goal HostLive HostLive.Samples StaticFlow ExampleGoals
set_option autoImplicit false
set_option maxRecDepth 8192

private def argument (x : Schema.Example) (s : String) : Schema.Example :=
  {x with args := x.args.map fun a => {a with before := {a.before with kind := .Int s}}}

private def answer (x : Schema.Example) : Schema.Example :=
  {x with outcome := x.outcome.map fun v => {v with kind := .Bool false}}

private def changed (p : Schema.Program) (es : List Schema.Example) (truth : Bool) : IO Unit := do
  let q := {p with examples := es}
  unless Scalar.declarations q == truth do failCase "unexpected declaration truth"
  if FilesExamples.check q || FilesExamples.verify q then failCase "accepted different examples"

private def replay (p : Schema.Program) (x : Schema.Example) : IO Unit := do
  let [⟨⟨.Int s,.Int .U8,_⟩,none⟩] := x.args | failCase "input"
  let some z := s.toInt? | failCase "input integer"
  let some ⟨.Bool b,.Bool,_⟩ := x.outcome | failCase "result"
  let some ts := transcript p x | failCase "declaration"
  let some f := p.fns[x.callee]? | failCase "callee"
  let some store := Calls.prepare p f [number z .U8] | failCase "byte input"
  let some c := Raw.beginAt machine p x.callee | failCase "entry"
  let obs : Machine.Obs := fun _ _ => []
  let tape : Machine.Tape obs := fun _ a => Host.fallback obs a.call a.initial
  let budget : Budget := ⟨2,1⟩
  let .success out := drive machine (Machine.engine obs) p f budget 24 c
    ⟨Calls.boot f x.callee store budget,Effects.World.finite [],tape⟩ | failCase "execution"
  unless ts.length == 2 && ts.all (fun pair => decide (pair.1 = .example)) &&
      out.value == bit (z == 37) && ((out.value == bit b) == x.positive) &&
      out.state.ticks == 2 && Calls.finish p out.memory.calls out.value do
    failCase s!"example outcome {x.name.name}"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected Files"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless FilesExamples.verifyBytes bs do failCase "combined Files certificate"
  let some p := WindowRows.decode bs | failCase "Files decode"
  let [a,b] := p.examples | failCase "two declarations"
  replay p a
  replay p b
  for pair in [[argument a "7",b],[a,argument b "37"],[answer a,b],[a,answer b],
      [{a with positive := false},b],[a,{b with positive := true}],[a,argument b "256"]] do
    changed p pair false
  for pair in [[b,a],[a],[a,b,b],[a,argument b "8"],[a,{b with name := a.name}]] do
    changed p pair true
  IO.println "Files 12 body and 4 declaration questions, 2 example returns, 7 false and 5 changed true declarations"
