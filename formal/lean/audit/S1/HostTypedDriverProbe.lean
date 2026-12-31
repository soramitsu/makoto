import HostTypedDriverRefusal

/-! Drive both byte engines on the demonstrated conditional and a
    changed instruction. A longer cycle and nested self-calls exercise
    independent inputs to the same proof search. -/
open Makoto.S1 Raw Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Ranked.LexRank Ranked.LexRank.Fixture Ranked.LexRank.Groups.Demo
open Ranked.LexRank.Driver.Selection
set_option autoImplicit false
set_option maxRecDepth 65536

private def fail {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("definition replay " ++ msg))

private def obs : HostBox.Obs := fun _ _ => []
private def input : Calls.Oracle := fun i => some (UInt8.ofNat (7*i+34))
private def request (flag : Bool) (b : Budget) (n : Nat) : HostBox.Request obs :=
  ⟨0,[bit flag],b,n,(fun _ => true),73,
    fun _ a => Host.fallback obs a.call a.initial,
    ⟨fun _ => some 41,6,[70],[2],[.time]⟩,input⟩

private def execute (bs : List UInt8) (flag : Bool) (ret : Int) : IO Unit := do
  let b : Budget := ⟨16,1⟩
  let .success a := Calls.streamedEntry bs 0 [bit flag] b 164 input | fail "ordinary"
  let .success h := HostReserve.entry bs (request flag b 164) | fail "allocator"
  unless a.value == Full.number ret .U8 && h.value == a.value && a.state.ticks == h.state.ticks &&
      a.memory.input 0 == input 0 && h.memory.host.calls.input 0 == input 0 do fail "result"
  for (budget,k) in [(Budget.mk 16 0,164),(Budget.mk 1 1,164),(Budget.mk 16 1,1)] do
    let .rejected .limit site ticks := Calls.streamedEntry bs 0 [bit flag] budget k input |
      fail "ordinary budget"
    let .rejected .limit pos count := HostReserve.entry bs (request flag budget k) |
      fail "allocator budget"
    unless site == pos && ticks == count do fail "different refusal"

private def verify (bs : List UInt8) (u : Groups.Scheme) (n : Nat) :=
  Generated.Groups.Replay.verify bs u 64 n

private def accept (bs : List UInt8) (u : Groups.Scheme) (n : Nat) : IO Unit := do
  let some (_,t) := verify bs u 64 | fail "verification failed"
  unless (published t).length == n && (extra t).isEmpty do fail "regenerated rows"
  if (verify bs u 2).isSome || (verify bs u 0).isSome ||
      (verify (bs ++ [0]) u 64).isSome then fail "malformed bytes or exhausted proof budget"

private def changed (bs : List UInt8) (u : Groups.Scheme) (verdicts : List Bool) : IO Unit := do
  let some (p,t,[]) := Generated.Groups.inspect bs u 64 | fail "false claim not generated"
  unless (published t).map (Generated.Groups.Replay.accepts p 64) == verdicts &&
      (verify bs u 64).isNone do fail "accepted false claim"

private def relay (k : Nat) : Schema.SpecFn :=
  {second with name := ⟨"main","relay" ++ toString k⟩
               body := Fixture.number (.Call (k+2) [x,y,z])}

private def above : Schema.SpecFn :=
  {first with name := ⟨"main","outside"⟩,recursive := false,decreases := [],body := call x y}

private def ring (n : Nat) : Schema.Program :=
  {program "1" with specFns := first :: ((List.range n).map relay ++ [second,above])}

private def ranks (n : Nat) : Groups.Scheme :=
  ⟨0,[0,1],n+1⟩ :: ((List.range n).map (fun k => ⟨0,[1,0],n-k⟩) ++
    [⟨0,[1,0],0⟩,⟨1,[],0⟩])

private def computed (lhs rhs : String) :=
  let f := Driver.Selection.branch "1"
  let g := {f with
    locals := f.locals ++ [⟨.Temp 0,.Int .U8,false,false,sp⟩]
    body := some [⟨.If (.Copy 0)
      [⟨.Let 1 (.Binary .Add (.Const (.Int lhs .U8)) (.Const (.Int rhs .U8))),1,sp⟩,
       ⟨.Return (some (.Copy 1)),2,sp⟩]
      [⟨.Return (some (.Const (.Int "0" .U8))),3,sp⟩],0,sp⟩]}
  Calls.Series.Demo.bytes {program "1" with fns := [g]}

def main : IO Unit := do
  let u := Groups.Demo.policy
  accept (core "1") u 3
  accept (raw "1") u 2
  accept (Fixture.bytes "1") [⟨0,[0,1],0⟩] 4
  let extra := Calls.Series.Demo.bytes (ring 4)
  accept extra (ranks 4) 3
  accept (computed "1" "0") u 4
  changed (computed "0" "0") u [true,true,false,true]
  changed (computed "255" "1") u [true,false,false,true]
  let .rejected .overflow _ _ := Calls.streamedEntry (computed "255" "1") 0 [bit true]
      ⟨16,1⟩ 164 input | fail "missed overflow"
  changed (core "0") u [true,false,true]
  changed (raw "0") u [true,false]
  changed (Fixture.bytes "0") [⟨0,[0,1],0⟩] [true,true,true,false]
  for b in [true,false] do
    execute (core "1") b (digit b)
    execute extra b (digit b)
    execute (computed "1" "0") b (digit b)
    execute (core "0") b 0
  if (verify extra ((ranks 4).set 2 ⟨0,[1,0],4⟩) 64).isSome then fail "invalid phase"
  let p := program "1"
  let invoke := Driver.invoke p (Driver.eval p 32)
  if (invoke 0 [1]).isSome || (invoke 0 [1,1,1]).isSome || (invoke 9 []).isSome ||
      (Driver.invoke p (Driver.eval p 1) 0 [1,1]).isSome then fail "bad invocation"
  let run := Driver.eval p 16 (.given first [.int 3,.int 4])
  if (run (lit "bad")).isSome || (run (Fixture.number (.Local 7))).isSome ||
      (run (Fixture.number (.Binary .Div x (lit "0")))).isSome ||
      (run (Fixture.number (.Binary .Eq x y))).isSome then fail "default value"
  unless run (Fixture.number (.Binary .Mul x y)) == some 12 &&
      run (Fixture.number (.Binary .Div y x)) == some 1 &&
      run (Fixture.number (.If (Fixture.test (.Binary .Eq x y)) x y)) == some 4 do
    fail "integer operations"
  IO.println "Replayed five recursive packages, rejected four wrong results and one overflow. Both byte engines matched on eight returns and twenty-four resource refusals."
