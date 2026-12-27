import ThreadConstructorFacts
import DataBytes

/-! Exercise the two constructor call sites in the released Echo
    program in isolation. The symbol table has the declared local
    count and no prior facts. The theorem handles arbitrary prior
    facts whose free names are below the fresh index. -/
open Makoto.S1 Schema Raw Full Goal ThreadQuestions
set_option autoImplicit false
set_option maxRecDepth 8192

private def issue {α : Type} (s : String) : IO α := throw (IO.userError s)

private def projected (p : Program) (i site expectedDst : Nat) (expected : Bool) : IO Unit := do
  let some f := p.fns[i]? | issue "caller"
  let some g := p.fns[15]? | issue "callee"
  let some code := f.body | issue "body"
  let [⟨.Call (some d) (.Fn 15) [] [],_,_⟩] := code.filter (·.site == site) | issue "call site"
  unless d == expectedDst do issue "destination"
  let σ : Sym := {cur := List.replicate f.locals.length none}
  let vers := List.replicate f.locals.length 0
  let some out := call p f [] site 4 vers σ (some d) 15 [] | issue "call"
  let some τ := out.next | issue "continuation"
  let some c := StatsConstructor.plan p g | issue "constructor plan"
  let .success returned := Calls.enter p 15 [] StatsConstructor.budget 3 | issue "constructor execution"
  unless returned.value == c.result && out.used == 2 && out.goals.isEmpty && out.exits.isEmpty &&
      out.vers == vers.set d 1 && τ.cur == σ.cur.set d (some (replyName c 5)) &&
      τ.binders.length == 2 && τ.facts == createdFacts c 4 do issue "unexpected call frame"
  let order := StatsRefinement.accepts p c.refined returned.value
  let post := g.ensures.all (fun a => StatsConstructor.satisfied returned.value a == some true)
  unless StatsConstructor.verdict p g == some expected && (order && post) == expected do
    issue "wrong constructor decision"

def main (args : List String) : IO Unit := do
  let [path] := args | issue "expected echo.json"
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some tree := jsonAt (bytes.length+1) bytes | issue "Core JSON"
  unless Windows.CoreBytes.encode (bytes.length+1) tree == some (packQuick bytes) do
    issue "noncanonical Core"
  let some p := Schema.decode tree | issue "Core"
  let some g := p.fns[15]? | issue "constructor"
  let some (⟨.Let 0 (.Struct base [.Const (.Int "0" .U64),.Const (.Int "0" .U64)]),s,sp⟩ :: tail) :=
    g.body | issue "construction"
  let changed := fun x y =>
    let fields := [Operand.Const (.Int x .U64),Operand.Const (.Int y .U64)]
    let edit := {g with body := some (⟨.Let 0 (.Struct base fields),s,sp⟩::tail)}
    {p with fns := p.fns.set 15 edit}
  for (i,site,d) in [(10,11,7),(18,0,0)] do
    projected p i site d true
    projected (changed "0" "1") i site d false
    projected (changed "1" "0") i site d false
  IO.println "2 isolated Echo calls. Both shapes generated all four facts. 4 altered constructor decisions failed."
