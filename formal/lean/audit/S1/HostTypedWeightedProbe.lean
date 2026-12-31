import HostTypedWeightedExecution
import HostTypedWeightedNegative

/-! Check real decoded execution and the two formerly unproved
    obligations, including changes to evidence alone and to a callee's
    declared lower bound. The latter invalidates just one claim. -/
open Makoto.S1 Raw Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Ranked.LexRank Ranked.LexRank.Symbolic
open Ranked.LexRank.Symbolic.Guarded.Weighted.Sample
set_option autoImplicit false
set_option maxRecDepth 65536

private def fail {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("integer cuts " ++ msg))

private def obs : HostBox.Obs := fun _ _ => []
private def input : Calls.Oracle := fun i => some (UInt8.ofNat (9*i+27))
private def request (a b : Int) (steps depth n : Nat) : HostBox.Request obs :=
  ⟨0,Addition.args a b,⟨steps,depth⟩,n,(fun _ => true),73,
    fun _ z => Host.fallback obs z.call z.initial,
    ⟨fun _ => some 41,6,[70],[2],[.time]⟩,input⟩

private def trial (bs : List UInt8) (a b : Int) : IO Unit := do
  let .success plain := Calls.streamedEntry bs 0 (Addition.args a b) ⟨8,1⟩ 84 input | fail "ordinary"
  let .success host := HostReserve.entry bs (request a b 8 1 84) | fail "allocator"
  unless plain.value == Full.number (a+b) .U64 && host.value == plain.value &&
      plain.state.ticks == host.state.ticks && plain.memory.input 0 == input 0 &&
      host.memory.host.calls.input 0 == input 0 do fail "wrong value or input"

private def verify (bs : List UInt8) (ev : Generated.Groups.Combinations.Certificate) (n : Nat := 16) :=
  Generated.Groups.Combinations.verify bs Addition.ranks hints witnesses ev 64 n

private def dimensions : IO Unit := do
  let initialRows := List.replicate 64 (Form.constant 1)
  let steps := (List.range 12).map fun k => (⟨List.replicate (64+k) 1,1⟩ : Guarded.Weighted.Cut)
  let some ts := Guarded.Weighted.extend initialRows steps | fail "long proof"
  unless ts.length == 76 && ts.getLast? == some (Form.constant (64*2^11)) do fail "last row"
  let half := Guarded.Weighted.checked [Form.constant (-1)] ⟨[1],2⟩
  unless half == some (Form.constant (-1)) do fail "negative rounding"
  let some facts := Guarded.Weighted.extend [⟨-7,[1]⟩,⟨6,[-1]⟩] [⟨[1,1],1⟩] | fail "sum"
  unless Guarded.Weighted.contradictory facts do fail "missed contradiction"

private def refuse (ev : Generated.Groups.Combinations.Certificate) (why : String) : IO Unit := do
  if (verify core ev).isSome then fail why

private def malformed : IO Unit := do
  refuse ⟨Guarded.Weighted.Sample.bodies,claims.drop 1⟩ "short transcript"
  refuse ⟨Guarded.Weighted.Sample.bodies,claims ++ [[]]⟩ "long transcript"
  refuse ⟨Guarded.Weighted.Sample.bodies,claims.reverse⟩ "wrong positions"
  refuse ⟨Guarded.Weighted.Sample.bodies.tail,claims⟩ "missing declaration"
  refuse ⟨Guarded.Weighted.Sample.bodies ++ [{}],claims⟩ "extra declaration"
  refuse ⟨[⟨firstBound,bodySteps,[]⟩,{}],claims⟩ "wrong induction branch"
  refuse ⟨[⟨firstBound,[],bodySteps.reverse⟩,{}],claims⟩ "forward reference in body"
  refuse ⟨[⟨[],[],bodySteps⟩,{}],claims⟩ "missing rank bound"
  refuse ⟨Guarded.Weighted.Sample.bodies,claims.set 4 [joint,secondBound]⟩ "forward reference in claim"
  refuse ⟨Guarded.Weighted.Sample.bodies,claims.set 4 [secondBound]⟩ "missing joint bound"
  refuse ⟨Guarded.Weighted.Sample.bodies,claims.set 4 [secondBound,⟨[0,0,1,0,5,1],1⟩]⟩ "wrong multiplier"
  refuse ⟨Guarded.Weighted.Sample.bodies,claims.set 0 [⟨[],1⟩]⟩ "malformed proof on independent claim"
  for cut in ([⟨[0,1,0,0],2⟩,⟨[0,1,0,0,0,0],2⟩,⟨[0,0,0,0,0],1⟩,
      ⟨[-1,1,0,0,0],1⟩,⟨secondBound.weights,0⟩,⟨secondBound.weights,-2⟩,
      ⟨secondBound.weights,3⟩] : Guarded.Weighted.Steps) do
    refuse ⟨Guarded.Weighted.Sample.bodies,claims.set 1 [cut]⟩ "invalid cut"

def main : IO Unit := do
  dimensions
  let some (p,t) := verify core evidence | fail "acceptance"
  let denied := ((published t).zipIdx.filter fun (c,_) =>
    !Generated.Groups.Preconditions.accepts p hints 16 c).map Prod.snd
  unless (published t).length == 15 && (extra t).isEmpty && denied == [1,4] do
    fail "coverage"
  if (Generated.Groups.Preconditions.verify core Addition.ranks hints witnesses 64 16).isSome ||
      (verify (core ++ [0]) evidence).isSome || (verify core evidence 0).isSome ||
      (verify core evidence 2).isSome then fail "scope or budget"
  let top := Goal.high .U64
  for (a,b) in [(0,0),(1,2),(20000,30000),(top,0),(0,top),(top-1,1),(2^63,2^63-1)] do
    trial core a b
  if let .success _ := Calls.streamedEntry core 0 (Addition.args top 1) ⟨8,1⟩ 84 input then
    fail "overflow"
  if let .success _ := HostReserve.entry core (request top 1 8 1 84) then fail "host overflow"
  malformed
  let bs := Calls.Series.Demo.bytes (program "2")
  let some (q,changed,[]) := Generated.Groups.inspect bs Addition.ranks 64 | fail "mutation inspection"
  let failed := (((published changed).zip claims).zipIdx.filter fun ((c,steps),_) =>
    !Generated.Groups.Combinations.accepts q hints 16 steps c).map Prod.snd
  unless failed == [4] && (verify bs evidence).isNone do fail s!"bad mutation {failed}"
  IO.println "Checked 15 regenerated claims including two requiring integer cuts. Both engines matched seven U64 sums. Rejected the false joint bound, overflow and malformed certificates."
