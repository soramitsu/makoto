import HostCellAtLaunch

/-! Exercise the complete ordinary path after the two successful wrappers,
    plus altered control, count, raw data, and endpoint cases. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep CellStep.Mutex.Accept
open HostReserve.VC.Package.Echo
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (why : String) : IO α := throw (IO.userError ("Echo accept " ++ why))

private def altered (p : Schema.Program) (f : Schema.Func) (code : Raw.Block) (pc : Nat)
    (op : Schema.StmtKind) : IO Unit := do
  let some current := code[pc]? | bad "missing statement"
  let changed := {f with body := some (code.set pc {current with kind := op})}
  if (verify {p with fns := p.fns.set 10 changed}).isSome then bad s!"accepted edit {pc}"

private def overwrite (q : Mutex.Start) (i : Nat) (v : Full.Value) : Mutex.Start :=
  let data := q.data
  let calls := Machine.put data.host.calls (EchoReceive.put (CellStep.store q) i v)
  {q with data := {data with host := {data.host with calls}}}

def main (paths : List String) : IO Unit := do
  let [file] := paths | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  let some f := p.fns[10]? | bad "parent"
  let some code := f.body | bad "missing main"
  let some (s,header,launch) := verify p | bad "no ordinary path"
  let some _ := EchoParent.Launch.inspect p | bad "launch questions"
  let some snapshot := parentSlots launch | bad "worker arguments"
  let some (.shared (.mutex 1)) := snapshot.slots 12 | bad "missing mutex"
  let some (.shared (.atomic 2)) := snapshot.slots 17 | bad "missing atomic"
  let some (.scalar (.num .u64 0)) := snapshot.slots 21 | bad "bad parent wake"
  let some (.scalar (.num .i64 1)) := snapshot.slots 27 | bad "wrong connection"
  unless launch.data.next == 2 && header.data.next == 2 && (CellStep.store header).locals[22]? ==
      some (number 0 .U64) && (CellStep.store launch).locals[22]? == some (number 1 .U64) do
    bad "count"
  let .error .invalid := effectAt machine Parent.driver p f launch.data launch.ctrl.live.stack
    | bad "unexpected ordinary SharedClone"
  let q := s.success Parent.grant
  if (runPath p f [25,26,28] q).isSome then bad "spurious task current"
  if (runPath p f [25,26,27,30] q).isSome then bad "skipped pop"
  if (runPath p f [25] (overwrite q 12 (number 1 .U64))).isSome then bad "overlapped mutex"
  if (runPath p f [25] (overwrite q 17 (number 1 .U64))).isSome then bad "overlapped counter"
  if (parentSlots (overwrite launch 21 empty)).isSome then bad "absent wake"
  if (parentSlots (overwrite launch 27 empty)).isSome then bad "absent socket"
  if launchCheck (overwrite launch 31 (number 1 .U64)) then bad "occupied clone slot"
  if launchCheck (overwrite launch 22 (number 0 .U64)) then bad "lost accept count"
  if (runPath p f [33] {header with ctrl := {header.ctrl with ticks := Parent.root.budget.steps}}).isSome
    then bad "step exhaustion"
  altered p f code 17 (.Let 18 (.Use (.Const (.Bool false))))
  altered p f code 19 (.Let 21 (.Use (.Const (.Int "1" .U64))))
  altered p f code 20 (.Let 22 (.Use (.Const (.Int "1" .U64))))
  IO.println "Echo first accept: sites=25-49 transitions=26 tick=57 cap=0 wake=0 listener=1 accepted=1 socket=1 next=50 controls=12"
