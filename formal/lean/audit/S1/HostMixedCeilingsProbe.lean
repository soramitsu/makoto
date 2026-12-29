import HostMixedCeilings

/-! Independently recompute each entry ceiling on the real service.
    Compare one threshold against all scans, including the two strict
    wrapper boundaries and entry deadlines beyond the service floor. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open HostReserve.VC.Package.Echo.Parent (root inputsAt)
open Coverage.Transcript.Startup
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo allocation ceiling " ++ msg))

private def check (p : Schema.Program) (flip : Nat) (expected : Option Nat) : IO Unit := do
  let o := fun j => j != flip
  let req := HostReserve.VC.actual (Coverage.Transcript.Startup.input 0 32 38) o (inputsAt 1)
  let .handoff q := Entry.Dispatch.start p req | bad "handoff"
  let r := Clock.pool q
  let rest := Clock.renew p req 64 32 root.budget
  let cap := Offset.Answers.threshold p req.budget.depth o rest 7 r q
  unless cap == expected do bad s!"unexpected threshold for {flip}"
  for i in [0,29,30,34,35,128,100003] do
    let b := (Entry.recap req i).budget
    let full := Offset.Answers.scan p b o rest 7 r q
    unless full == Offset.Answers.permits i cap do bad s!"scan at {i}"
    let cut := if full then 7 else 0
    let run := Constructor.machine p b o rest
    match Offset.advance run cut r q with
    | .exit x =>
      unless full && flip < 2 && x == number 2 .U8 do bad "incorrect exit"
    | .running t =>
      let some (.live 10 v) := t.tasks.read 1 | bad "parent"
      if full then
        unless flip == 2 && v.data.next == 2 && v.ctrl.ticks == 57 do bad "missing launch"
      else
        unless !full && flip < 2 && v.data.next == 0 && v.ctrl.ticks == 28 do bad "lost input"
    | .fault _ => bad "unexpected fault"

def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,_) := Entry.Transcript.listen bs 1 | bad "listener"
  check p 0 (some 29)
  check p 1 (some 34)
  check p 2 none
  IO.println ("Echo matched 21 scans and residual states to thresholds 29, 34 and unrestricted. " ++
    "Checked 6 exits, 7 launches and 8 retained handoffs.")
