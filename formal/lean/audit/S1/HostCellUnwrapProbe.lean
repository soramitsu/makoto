import HostCellUnwrapPath

/-! Both decoded switch windows with isolated, disjoint frames. The full
    entry proof supplies the publication preceding each such window. -/
open Makoto.S1 Raw.Full HostLive HostLive.StaticFlow.CellStep SharedCells
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def obs : Machine.Obs := fun _ _ => []

private def prepareAt (p : Schema.Program) (code : Raw.Block) (pc : Nat)
    (k : Tasks.Kind) (grant : Bool) : Option (Node obs) := do
  let f ← p.fns[10]?
  let store ← Calls.prepare p f []
  let calls := Calls.boot f 10 store ⟨44,3⟩
  let host : Machine.Memory obs :=
    ⟨calls,Effects.World.finite [],fun _ site => Host.fallback obs site.call site.initial⟩
  let aux : Frame := match k with
    | .mutex => fun _ => none
    | .atomic => setSlot (fun _ => none) 12 (some (.shared (.mutex 1)))
  let value := if grant then some (wrapped ⟨7,k,match k with | .mutex => 2 | .atomic => 3⟩) else none
  return ⟨⟨⟨10,[.block ⟨code,pc⟩],false,false⟩,[],41⟩,
    ⟨host,13,[5,9]⟩,setSlot aux (optionSlot k) (some (.optional value))⟩

private def alter (q : Node obs) (i : Nat) (v : Option Makoto.S1.Value) : Node obs :=
  {q with aux := setSlot q.aux i v}

private def test (p : Schema.Program) (code : Raw.Block) (k : Tasks.Kind) (grant : Bool) : IO Nat := do
  let pc := match k with | .mutex => 11 | .atomic => 15
  let i := optionSlot k
  let cost := if grant then 3 else denialCost k
  let b : Raw.Budget := ⟨41+cost,3⟩
  let some q := prepareAt p code pc k grant | bad "unavailable parent"
  let some (out,result) := unwrap p b q k | bad "valid arm refused"
  unless out.data.next == 13 && out.data.stock == [5,9] && out.ctrl.ticks == 41+cost &&
      (out.aux i).isNone && (out.aux (i+1)).isNone && (out.aux (i+2)).isNone do
    bad "stale source, cursor, or temporary"
  let atomic := match k with | .mutex => false | .atomic => true
  if atomic && (out.aux 12).isSome != grant then bad "mutex lifetime"
  if grant then
    let [.block cur] := out.ctrl.live.stack | bad "unclosed arm"
    let some x := out.aux (i+3) | bad "lost shared reference"
    unless x.same (wrapped ⟨7,k,match k with | .mutex => 2 | .atomic => 3⟩) && result.isNone && cur.pc == pc+2 do bad "invalid grant"
  else
    unless result == some (number 2 .U8) && (out.aux (i+3)).isNone do bad "invalid denial"
  if (unwrap p ⟨40+cost,3⟩ q k).isSome then bad "step overrun"
  if (unwrap p b (alter q i none) k).isSome then bad "moved optional reused"
  if (unwrap p b (alter q i (some (.optional (some (.shared (.mutex 0)))))) k).isSome then
    bad "invalid handle consumed"
  let some arm := code[pc]? | bad "missing switch"
  let .Switch src [yes,no] := arm.kind | bad "wrong switch"
  let replacement := {arm with kind := .Switch src [yes,{no with body := []}]}
  let edits := code.set pc replacement
  let some wrong := prepareAt p edits pc k grant | bad "bad switch setup"
  if (unwrap p b wrong k).isSome then bad "erased denial"
  if grant then
    for dst in [i+1,i+2,i+3] do
      if (unwrap p b (alter q dst (some (.shared (.mutex 3)))) k).isSome then
        bad "overwrote a live reference"
    let skip := code.set (pc+1) arm
    let some off := prepareAt p skip pc k grant | bad "bad move setup"
    if (unwrap p b off k).isSome then bad "missing final move"
    return 8
  if atomic then
    if (unwrap p b (alter q 12 none) k).isSome then bad "dropped absent mutex"
    if (unwrap p b (alter q 12 (some (.shared (.atomic 4)))) k).isSome then bad "wrong drop kind"
    return 6
  return 4

def main (args : List String) : IO Unit := do
  let [path] := args | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := EchoLock.decode bs | bad "invalid Core"
  let some f := p.fns[10]? | bad "entry"
  let some code := f.body | bad "missing entry body"
  let mut controls := 0
  for k in [Tasks.Kind.mutex,.atomic] do
    for grant in [false,true] do
      controls := controls + (← test p code k grant)
  IO.println s!"Echo shared unwrap: windows=2 branches=4 step_costs=2,3,3,3 controls={controls}"
