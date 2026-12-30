import HostTypedSymbolicNegative

/-! Replay both declarations and an independent three-argument
    recurrence. Compare actual checked arithmetic with U64 boundary
    cases, and distinguish domain, overflow and return failures. -/
open Makoto.S1 Raw Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Ranked.LexRank Ranked.LexRank.Fixture Ranked.LexRank.Symbolic.Addition
set_option autoImplicit false
set_option maxRecDepth 65536

private def fail {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("symbolic induction " ++ msg))

private def verify (bs : List UInt8) (u : Groups.Scheme) (h : Symbolic.Table) (n : Nat) :=
  Generated.Groups.Induction.verify bs u h 64 n

private def obs : HostBox.Obs := fun _ _ => []
private def input : Calls.Oracle := fun i => some (UInt8.ofNat (9*i+27))
private def request (a b : Int) (steps depth n : Nat) : HostBox.Request obs :=
  ⟨0,args a b,⟨steps,depth⟩,n,(fun _ => true),73,
    fun _ z => Host.fallback obs z.call z.initial,
    ⟨fun _ => some 41,6,[70],[2],[.time]⟩,input⟩

private def trial (bs : List UInt8) (a b : Int) : IO Unit := do
  let .success plain := Calls.streamedEntry bs 0 (args a b) ⟨8,1⟩ 84 input | fail "ordinary"
  let .success host := HostReserve.entry bs (request a b 8 1 84) | fail "allocator"
  unless plain.value == Full.number (a+b) .U64 && host.value == plain.value &&
      plain.state.ticks == host.state.ticks && plain.memory.input 0 == input 0 &&
      host.memory.host.calls.input 0 == input 0 do fail "wrong value or input"

private def reject (p : Schema.Program) (summary : Bool) (verdicts : List Bool) : IO Unit := do
  let bs := Calls.Series.Demo.bytes p
  let some (q,t,[]) := Generated.Groups.inspect bs ranks 64 | fail "changed packet not generated"
  unless (published t).map (Generated.Groups.Induction.accepts q hints 32) == verdicts &&
      Symbolic.review q hints 32 == summary && (verify bs ranks hints 32).isNone do
    fail "missed counterexample"

private def triple : Schema.Program :=
  let g := transfer "1"
  let z := Fixture.number (.Local 2)
  let step := Fixture.number (.Call 0 [Fixture.sub x "1",plus y (lit "2"),z])
  let one := {g with
    params := [0,1,2]
    locals := g.locals ++ [⟨.Source "z" 0,.MathInt,false,false,sp⟩]
    body := Fixture.number (.If (gt x) step (Fixture.number (.Binary .Sub y z)))
    recursive := true
    decreases := [x]}
  let f := Symbolic.Addition.execute true true
  let app := Fixture.number (.Call 0 [Symbolic.Addition.operand 0,Symbolic.Addition.operand 1,Symbolic.Addition.operand 0])
  let post := Fixture.test (.Binary .Eq Symbolic.Addition.result app)
  {original with specFns := [one],fns := [{f with ensures := [⟨post,.SpecFile,sp⟩]}]}

def main : IO Unit := do
  let array := Calls.Series.Demo.bytes triple
  let scheme : Groups.Scheme := [⟨0,[0],0⟩]
  let coeff : Symbolic.Table := [⟨0,[2,1,-1]⟩]
  let some (_,t) := verify core ranks hints 32 | fail "mutual"
  let some (_,t') := verify array scheme coeff 32 | fail "direct"
  unless (published t).length == 2 && (published t').length == 3 do fail "missing rows"
  for (bs,u,h) in [(core,ranks,hints),(array,scheme,coeff)] do
    if (verify bs u [] 32).isSome || (verify bs u h 0).isSome || (verify bs u h 2).isSome ||
        (verify (bs ++ [0]) u h 32).isSome || (Generated.Groups.Replay.verify bs u 64 256).isSome then
      fail "scope or budget"
    let top := Goal.high .U64
    for (a,b) in [(0,0),(1,2),(20000,30000),(top,0),(0,top),(top-1,1),(2^63,2^63-1)] do
      trial bs a b
    for (steps,depth,n) in [(0,1,84),(8,0,84),(8,1,0)] do
      let .rejected .limit i ticks := Calls.streamedEntry bs 0 (args top 0) ⟨steps,depth⟩ n input |
        fail "ordinary budget"
      let .rejected .limit j ticks2 := HostReserve.entry bs (request top 0 steps depth n) |
        fail "allocator budget"
      unless i == j && ticks == ticks2 do fail "different budget refusal"
  reject wrong true [true,false]
  reject (exampleProgram true false "1") true [false,true]
  reject (exampleProgram true true "2") false [true,true]
  let .success bad := Calls.streamedEntry (Calls.Series.Demo.bytes wrong) 0 (args 0 1) ⟨8,1⟩ 84 input |
    fail "missing wrong answer"
  unless bad.value == Full.number 0 .U64 do fail "wrong instruction"
  let overflow := Calls.Series.Demo.bytes (exampleProgram true false "1")
  let .rejected .overflow 0 _ := Calls.streamedEntry overflow 0 (args (Goal.high .U64) 1) ⟨8,1⟩ 84 input |
    fail "missing overflow"
  let step := exampleProgram true true "2"
  unless Driver.invoke step (Driver.eval step 24) 0 [1,0] == some 2 do fail "domain difference"
  for badHint in [[⟨0,[1,0]⟩,sumForm],[sumForm,⟨1,[1,1]⟩],[sumForm],[sumForm,sumForm,sumForm]] do
    if (verify core ranks badHint 32).isSome then fail "bad coefficients"
  if (verify array scheme [⟨0,[2,1,0]⟩] 32).isSome then fail "dropped negative coefficient"
  let impossible := Fixture.test (.Binary .Lt x x)
  let empty := {(transfer "1") with params := [],locals := []}
  let guarded := {(transfer "1") with requires := [⟨impossible,.SpecFile,sp⟩]}
  for g in [empty,guarded] do
    let p := {original with specFns := [g,Symbolic.Addition.count]}
    if Symbolic.review p hints 32 || (verify (Calls.Series.Demo.bytes p) ranks hints 32).isSome then
      fail "vacuous domain"
  IO.println "Checked symbolic addition with mutual and direct recursion. Both engines matched on fourteen U64 sums and six resource refusals. Rejected wrong returns, missing bounds, invalid summaries and empty domains."
