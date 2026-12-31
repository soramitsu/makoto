import HostTypedGuardedExecution
import HostTypedGuardedNegative
import HostTypedGuardedEmpty

/-! Ordinary and allocator-backed execution of a mutually recursive
    specification pair and a direct recurrence with equivalent
    differently oriented guards. Mutations isolate domain failures
    from the original rank, overflow and return checks. -/
open Makoto.S1 Raw Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Ranked.LexRank Ranked.LexRank.Fixture Ranked.LexRank.Symbolic
open Ranked.LexRank.Symbolic.Guarded.Transfer
set_option autoImplicit false
set_option maxRecDepth 65536

private def fail {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("recursive preconditions " ++ msg))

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

private def verify (bs : List UInt8) (u : Groups.Scheme) (h : Symbolic.Table)
    (ws : Guarded.Witnesses) (n : Nat) :=
  Generated.Groups.Preconditions.verify bs u h ws 64 n

private def direct : Schema.Program :=
  let step := Fixture.call (Fixture.sub x "1") (Addition.plus y (lit "1"))
  let a := Fixture.test (.Binary .Ge x (lit "0"))
  let b := Fixture.test (.Binary .Ge y (lit "0"))
  let c := Fixture.test (.Binary .Lt (Addition.plus x y) (Addition.plus cap (lit "1")))
  let g := {move "1" with
    body := Fixture.number (.If (Fixture.gt x) step y)
    recursive := true
    decreases := [x]
    requires := [⟨a,.SpecFile,sp⟩,⟨b,.SpecFile,sp⟩,⟨c,.SpecFile,sp⟩]}
  {original with specFns := [g]}

private def reject (p : Schema.Program) (misses : List Nat) : IO Unit := do
  let bs := Calls.Series.Demo.bytes p
  let some (q,t,[]) := Generated.Groups.inspect bs Addition.ranks 64 | fail "negative generation"
  let failed := ((published t).zipIdx.filter fun entry =>
    !Generated.Groups.Preconditions.accepts q Addition.hints 16 entry.1).map Prod.snd
  unless failed == misses && (verify bs Addition.ranks Addition.hints witnessRows 16).isNone do
    fail s!"expected failures {misses}, got {failed}"

def main : IO Unit := do
  let self := Calls.Series.Demo.bytes direct
  let rank : Groups.Scheme := [⟨0,[0],0⟩]
  for (bs,u,t,ws,amount) in [(core,Addition.ranks,Addition.hints,witnessRows,11),
      (self,rank,[Addition.sumForm],[[0,0]],9)] do
    let some (_,packet) := verify bs u t ws 16 | fail s!"acceptance {amount}"
    unless (published packet).length == amount && (extra packet).isEmpty do fail "missing claims"
    if (Generated.Groups.Induction.verify bs u t 64 32).isSome ||
        (verify (bs ++ [0]) u t ws 16).isSome || (verify bs u t ws 0).isSome ||
        (verify bs u t ws 2).isSome || (verify bs u t [] 16).isSome then fail "scope or budget"
    let top := Goal.high .U64
    for (a,b) in [(0,0),(1,2),(20000,30000),(top,0),(0,top),(top-1,1),(2^63,2^63-1)] do
      trial bs a b
  reject (Guarded.Transfer.source "2") [0]
  let tooSmall := Guarded.Transfer.le (Addition.plus x y) (Fixture.sub cap "1")
  let narrowed := {Guarded.Transfer.back with requires := (guards.take 2) ++ [tooSmall]}
  reject {original with specFns := [move "1",narrowed]} [2]
  reject {original with fns := [Addition.execute false true]} [10]
  reject {original with fns := [Addition.execute true false]} [8,9]
  for bad in [[[0,-1],[0,0]],[[1,Goal.high .U64],[0,1]],[[0],[0,1]],[[1,0],[0,1],[0,0]]] do
    if (verify core Addition.ranks Addition.hints bad 16).isSome then fail "witness"
  if (verify core Addition.ranks [Addition.sumForm,⟨1,[1,1]⟩] witnessRows 16).isSome then
    fail "wrong coefficients"
  let absent := Calls.Series.Demo.bytes impossibleSource
  unless (generate impossibleSource).isSome &&
      (verify absent Addition.ranks Addition.hints witnessRows 16).isNone do fail "empty domain"
  let top := Goal.high .U64
  unless (verify core Addition.ranks Addition.hints [[top,0],[0,top]] 16).isSome do
    fail "boundary witnesses"
  IO.println "Checked eleven mutual and nine direct claims with declared guards. Both engines matched fourteen U64 sums. Rejected invalid calls, missing bounds, wrong returns, false coefficients and empty domains."
