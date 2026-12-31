import HostTypedStatsScan

/-! Read original contracts for every executable body. Exercise the
    callback through HostReserve, including unordered inputs that must
    be rejected by the stronger public precondition. -/
open Makoto.S1 Raw.Full Raw.Full.Goal WindowsMeaning.Refinements EchoLock
set_option autoImplicit false
set_option maxRecDepth 65536

private def fail {α : Type} (why : String) : IO α :=
  throw (IO.userError ("Stats refinement " ++ why))

private def obs : HostBox.Obs := fun _ _ => []

private def request (fid : Nat) (args : List Raw.Full.Value) : HostBox.Request obs :=
  ⟨fid,args,⟨26,2⟩,26,fun k => k % 3 == 0,31,
    fun _ a => Host.fallback obs a.call a.initial,Effects.World.finite [some 5],Calls.noInput⟩

private def casesOf : List String :=
  ["codec","crypto","divrem","echo","files","fill","gate","ledger","mask","octet",
    "pair","search","tls","transfer","workspace"]

private def exercise (p : Schema.Program) : IO Unit := do
  let some ctor := p.fns[15]? | fail "constructor"
  let .success empty := HostReserve.enter p (request 15 []) | fail "construct"
  unless decide (empty.value = stats 0 0) &&
      ctor.ensures.all (fun c => StatsConstructor.satisfied empty.value c == some true) do
    fail "empty record"
  let high : Int := 18446744073709551615
  let trials : List (Int × Int × Int × Int) := [
    (0,0,0,0),(0,0,1,2),(89,71,1,4),(0,1,0,0),(high,high,1,1),(3,2,high,1),
    (7,7,0,high),(0,high,high,0),(8,3,1,6),(high-1,high-8,1,high)]
  for id in [13,16] do
    let some f := p.fns[id]? | fail "function"
    let [before] := f.requires | fail "requires"
    let after::_ := f.ensures | fail "ensures"
    for (r,s,x,y) in trials do
      let original := stats r s
      unless localRead original before.prop == some (decide (s ≤ r)) do fail "entry order"
      let req := request id [original,Record.word x,Record.word y]
      let .success out := HostReserve.enter p req | fail "record"
      let some result := out.memory.host.calls.live.store.locals[0]? | fail "return slot"
      let received := min high (r+x)
      unless decide (result = stats received (min (s+y) received)) &&
          localRead result after.prop == some true do fail "incorrect counters"
      if id == 13 then
        let .rejected .limit .. := HostReserve.enter p {req with budget := ⟨26,1⟩} |
          fail "shallow callback"
    let wrap := {before.prop with kind := .Old before.prop}
    if scan {p with fns := p.fns.set id {f with requires := [{before with prop := wrap}]}} [10] then
      fail "hidden input coercion"
    if scan {p with fns := p.fns.set id {f with ensures := [{after with prop := wrap}]}} [10] then
      fail "hidden output coercion"
  for id in [13,15,16] do
    if scan p [10,id] then fail "task slot"
  let some record := p.fns[16]? | fail "missing recorder"
  if scan {p with fns := p.fns.set 16 {record with body := some []}} [10] then
    fail "missing counter writes"
  let some constructorClause := ctor.ensures[0]? | fail "missing constructor clause"
  let edit := {constructorClause.prop with kind := .Coerce constructorClause.prop}
  let changed := {ctor with ensures := [{constructorClause with prop := edit}]}
  if scan {p with fns := p.fns.set 15 changed} [10] then
    fail "unexpected result coercion"

def main (args : List String) : IO Unit := do
  let [inputs] := args | fail "inputs"
  let mut bodies := 0
  let mut entries := 0
  let mut exits := 0
  for name in casesOf do
    let bs := (← IO.FS.readBinFile (System.FilePath.mk inputs / (name ++ ".json"))).data.toList
    let ids := if name == "echo" then [10] else []
    let some p := WindowsMeaning.Refinements.check bs ids | fail name
    unless p.package == name do fail "package name"
    for f in p.fns do
      if f.body.isSome then
        bodies := bodies + 1
        entries := entries + (f.requires.filter fun c => !ordinary c.prop).length
        exits := exits + (f.ensures.filter fun c => !ordinary c.prop).length
    if name == "echo" then exercise p
    if name == "gate" && (WindowsMeaning.Refinements.check bs.dropLast ids).isSome then
      fail "truncated program"
    IO.println s!"{name} checked executable coercions"
    (← IO.getStdout).flush
  unless bodies == 74 && entries == 2 && exits == 3 do fail "coverage"
  IO.println "Checked 74 bodies, 2 input and 3 output refinements, 21 runs, 10 shallow refusals and 10 rejected edits."
