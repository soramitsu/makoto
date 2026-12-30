import HostMixedWrapService

/-! Stop the caller at publication and force disagreement between
    the allocator and the task selection. Vary both service clocks. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Reader.Limit.Decision
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo option " ++ msg))

private def inspect (p : Schema.Program) (q : Mutex.Start) (second grant : Bool)
    (cursor : Nat) : IO Unit := do
  let kind : Tasks.Kind := if second then .atomic else .mutex
  let slot := optionSlot kind
  let steps := q.ctrl.ticks + (if second then 7 else 2)
  let cost := if grant || second then 3 else 2
  let o := fun i => if i == cursor + (if second then 1 else 0) then grant else true
  let b : Raw.Budget := ⟨steps,3⟩
  let d := FirstWrap.serving p Clock.packet 3 0 3 root.budget
  let m := machine p b o d
  let draws := if second then 5 else 2
  let some (.running pool) := execute m (Tasks.initial 10 q) (List.replicate draws (1,!grant))
    | bad "publication"
  let some (.live 10 u) := pool.tasks.read 1 | bad "listener"
  unless u.ctrl.ticks == steps && u.data.next == cursor + (if second then 2 else 1) &&
      pool.cells.next == (if second then 3 else 2) && (u.aux slot).isSome do bad "cursor"
  let some (v,outcome) := unwrap p ⟨steps+cost,3⟩ u kind | bad "exact clock"
  unless v.ctrl.ticks == steps+cost && (v.aux slot).isNone do bad "unwrap"
  if (unwrap p ⟨steps+cost-1,3⟩ u kind).isSome then bad "short clock"
  if grant then
    unless outcome.isNone && (v.aux (slot+3)).isSome do bad "missing handle"
  else
    unless outcome == some (number 2 .U8) && (v.aux 12).isNone do bad "failed cleanup"
  let low := FirstWrap.serving p Clock.packet 3 0 (cost-1) root.budget
  let .fault .limit := (machine p b o low).dispatch u | bad "short service"
  for (minimum,slice) in [(0,3),(57,13),(1,19)] do
    let rest := FirstWrap.serving p Clock.packet 3 minimum slice root.budget
    let driver := machine p b o rest
    for tick in [steps,38,67] do
      let w := {u with ctrl := {u.ctrl with ticks := tick}}
      match driver.dispatch w with
      | .ret reply => unless !grant && reply == number 2 .U8 do bad "wrong refusal"
      | .next z =>
        unless grant && z.ctrl.ticks == tick+3 && z.data.next == u.data.next &&
            (z.aux slot).isNone && (z.aux (slot+3)).isSome &&
            place Raw.machine z.ctrl.live.stack == (if second then 25 else 18) do bad "wrong grant"
      | _ => bad "intercepted branch"

def main (args : List String) : IO Unit := do
  let [file] := args.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  unless Shallow.Wrap.checked p && FirstWrap.acceptsOption p do bad "source"
  let some f := p.fns[10]? | bad "entry"
  let some (stmt :: rest) := f.body | bad "body"
  for pc in [11,12,15,16] do
    let changed := {f with body := some ((stmt :: rest).set pc stmt)}
    if FirstWrap.acceptsOption {p with fns := p.fns.set 10 changed} then bad "source mutation"
  for cursor in [0,23] do
    let a := {Clock.packet with next := cursor}
    let some (_,s) := Clock.setup bs a | bad "setup"
    for second in [false,true] do
      for grant in [false,true] do
        inspect p s.initial second grant cursor
  IO.println "Echo checked 72 renewed dispatches across both option sites. Rejected 8 short clocks, 8 short slices and 4 source edits."
