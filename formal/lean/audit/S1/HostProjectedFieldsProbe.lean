import HostProjectedFieldsPackage

/-! Check ordered and unordered statistics inputs, saturation,
    the constructor result and the mutable progress record. Keep
    the parent and worker slots outside this scalar entry rule. -/
open Makoto.S1 Schema Raw Full HostReserve.Projected
open Goal.WindowsMeaning.Refinements EchoLock
set_option autoImplicit false
set_option maxRecDepth 65536

private def bad {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def obs : HostBox.Obs := fun _ _ => []

private def run (p : Schema.Program) (i : Nat) (args : List Full.Value) :
    IO (Full.Value × Full.Store) := do
  let req : HostBox.Request obs :=
    ⟨i,args,⟨128,8⟩,128,fun _ => true,17,(fun _ a => Host.fallback obs a.call a.initial),
      Effects.World.finite [],Calls.noInput⟩
  let .rejected .limit _ _ := HostReserve.enter p {req with fuel := 0} | bad "fuel"
  let .success answer := HostReserve.enter p req | bad s!"function {i}"
  return (answer.value,answer.memory.host.calls.live.store)

private def controls (p : Schema.Program) : IO Unit := do
  for i in [7,10,14] do
    if Fields.accepts p .parent i then bad "non-ordinary slot"
  let some f := p.fns[5]? | bad "sender"
  let some first := f.ensures[0]? | bad "first"
  let .Binary .And left right := first.prop.kind | bad "progress"
  let .Binary .Eq projection rhs := right.kind | bad "acknowledged"
  let .Field target j := projection.kind | bad "field"
  for changed in [{projection with kind := .Field target 3},
      {projection with ty := .Int .I64},
      {projection with kind := .Field {target with kind := .Local 4} j}] do
    let test := {right with kind := .Binary .Eq changed rhs}
    let edit := {first with prop := {first.prop with kind := .Binary .And left test}}
    if Fields.clauses p {f with ensures := f.ensures.set 0 edit} then bad "wrong field"
  for i in [13,15,16] do
    let some g := p.fns[i]? | bad "function"
    let some c := g.ensures[0]? | bad "invariant"
    let .Binary .Le low high := c.prop.kind | bad "order"
    let reversed := {c with prop := {c.prop with kind := .Binary .Le high low}}
    let replacement := {g with ensures := g.ensures.set 0 reversed}
    if Fields.accepts {p with fns := p.fns.set i replacement} .parent i then bad "reversed order"

def main (args : List String) : IO Unit := do
  let [root] := args | bad "input directory"
  let dir := System.FilePath.mk root
  let bs := (← IO.FS.readBinFile (dir / "echo.json")).data.toList
  let observer := (← IO.FS.readBinFile (dir / "echo.ukehi")).data.toList
  let some p := Raw.decodeAll bs | bad "decode"
  for (i,n) in [(5,23),(13,2),(15,3),(16,10)] do
    let some f := p.fns[i]? | bad "table"
    unless Fields.accepts p .parent i do bad s!"clauses {i}"
    let some rows := HostLive.StaticFlow.EchoProgram.picked p f | bad "body"
    unless rows.length == n && rows.all (fun g => decide (g.cls ≠ .lemmaLaw)) do bad "count"
  controls p
  let (made,_) ← run p 15 []
  unless made == stats 0 0 do bad "constructor"
  let zero := number 0 .Usize
  let progress := Full.Value.node (.record 0) [zero,zero,number 0 .I64]
  let (sent,t) ← run p 5 [number 2 .I64,.node .array [],zero,progress]
  unless sent == zero && t.locals[3]? == some progress do bad "progress"
  for i in [13,16] do
    let some f := p.fns[i]? | bad "record"
    let [pre] := f.requires | bad "precondition"
    let some post := f.ensures[0]? | bad "postcondition"
    unless localRead (stats 0 1) pre.prop == some false do bad "unordered"
    let top : Int := 18446744073709551615
    let (_,result) ← run p i [stats (top-1) (top-8),Record.word 3,Record.word 16]
    let some updated := result.locals[0]? | bad "slot"
    unless updated == stats top top && localRead updated post.prop == some true do bad "order"
  unless (Fields.verify bs observer .parent [5,13,15,16]).isSome do bad "pair"
  IO.println "Matched 38 Echo body obligations for the sender, callback, constructor and recorder."
  IO.println "Checked four returns and four fuel limits. Rejected six source edits, two unordered inputs and three task slots."
