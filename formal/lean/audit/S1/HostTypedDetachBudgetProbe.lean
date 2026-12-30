import HostTypedDetachWhole

/-! Give the scheduler one unchanging budget for the entire checked
    window. Test all shorter clocks, both outcomes, both cursors and
    increased depths. No trial resumes from a failed configuration. -/
open Makoto.S1 Schema HostLive.StaticFlow.CellStep Mutex Mutex.Accept
open Cooperative Network Typed.Detach
open HostReserve.VC.Package.Echo.Parent (grant root)
open Raw.Full (number unit bit)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private abbrev V := Raw.Full.Value
private def codes : Codes V := ⟨number 0 .I64,bit true,bit false⟩

private def check {C : Type} (cur : Raw.Cursor C) (p : Program) (start : System C V)
    (yes : Bool) (depth steps : Nat) : IO Unit := do
  let x := Network.run cur p ⟨steps,depth⟩ codes start (stream unit yes)
  let t := x.pool
  let granted := yes && steps >= 62
  let detached := yes && steps >= 66
  unless t.seed == start.pool.seed && t.now == start.pool.now && t.current.id == 1 &&
      t.newCell == 3 && t.locks.isEmpty && t.cells 1 == some (some (EchoLock.stats 0 0)) &&
      t.cells 2 == some (some (EchoCounter.word 0)) && t.next == (if granted then 3 else 2) do
    fail "registration"
  match t.log with
  | [] => unless steps < 62 do fail "missing handle"
  | [(1,.handle none)] => unless !yes && steps >= 62 do fail "unexpected denial"
  | [(1,.handle (some 2))] => unless granted && !detached do fail "unexpected handle"
  | [(1,.unit),(1,.handle (some 2))] => unless detached do fail "premature detach"
  | _ => fail "unexpected scheduler operation"
  if granted then
    let [worker] := t.rest | fail "worker count"
    let some q := x.stack 2 | fail "worker stack"
    unless q.live.fid == 14 && q.ticks == 0 && worker.status.id == 2 &&
        worker.status.detached == detached do fail "changed worker"
  else
    unless t.rest.isEmpty && (x.stack 2).isNone do fail "invented worker"
  if steps < 66 then
    let .fault .steps := t.stop | fail "short execution"
    unless t.spent == max steps 57 + 1 do fail s!"wrong refusal at {steps}"
  else
    let .live := t.stop | fail "adequate execution"
    let some parent := x.stack 1 | fail "parent stack"
    unless t.spent == 66 && parent.ticks == 66 &&
        Raw.Full.place cur parent.live.stack == (if yes then 32 else 61) do fail "wrong continuation"

def main (args : List String) : IO Unit := do
  let rootDir::_ := args | fail "provide Windows Core directory"
  let bs := (← IO.FS.readBinFile (System.FilePath.mk rootDir / "echo.json")).data.toList
  let some (p,s) := Mutex.Accept.Decision.inspect bs | fail "decision"
  let some (_,_,launch,_,child) := Mutex.Accept.inspect p | fail "launch"
  let start := (registry s grant launch 197 123 []).state child.ctrl .start launch.ctrl
  for depth in [root.budget.depth,root.budget.depth+15] do
    for yes in [false,true] do
      for steps in (List.range 66 ++ [66,67,128,1000000] : List Nat) do
        check Raw.machine p start yes depth steps
        check Raw.source p (Network.observe Raw.machine start) yes depth steps
  IO.println "Echo single-budget runs matched 528 short clocks and 32 adequate clocks."
