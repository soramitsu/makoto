import HostMixedListenMinimum

/-! Exercise the three lower bounds on the Windows reader bodies.
    Check exact and delayed arrivals in the full mixed evaluator. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup Coverage.Transcript.Startup.Reader.Limit.Decision
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo minimum " ++ msg))

private def settings (a b : Host.Reply) : Machine.Tape emptyObs := fun n site =>
  let r : Host.Reply := if n == 0 then a else if n == 1 then b else ⟨1,[]⟩
  if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
  else Host.fallback emptyObs site.call site.initial

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  unless Minimum.checked p do bad "source"
  let mut edits := 0
  for (i,n,pcs) in [(8,8,[0,1,2,3,4,5]),(9,8,[0,1,2,3,4,5]),(15,3,[0,1])] do
    let some f := p.fns[i]? | bad "function"
    let some body := f.body | bad "body"
    let some ret := body.getLast? | bad "empty"
    let changed := fun replacement => {p with fns := p.fns.set i {f with body := replacement}}
    if Minimum.enough p i (n+1) || Minimum.checked (changed none) then bad "oversized or absent"
    for j in pcs do
      if Minimum.checked (changed (some (body.set j ret))) then bad s!"early return {i}/{j}"
      edits := edits+1
  let cases : List Host.Reply :=
    [⟨0,List.replicate 8 0⟩,⟨-4095,List.replicate 8 1⟩,⟨1,[50,1,2,3,4,5,6,7]⟩]
  let mut early := 0
  let mut late := 0
  for a in cases do
    for b in cases do
      let rs := settings a b
      let req := Coverage.Transcript.Startup.Offset.Ceiling.reference root rs 400
      let .handoff q := Entry.Dispatch.start p req | bad "handoff"
      let n := q.ctrl.ticks
      if a.status ≤ 0 && b.status ≤ 0 then
        unless n == 28 do bad "minimum"
        early := early+1
      else
        unless 28 < n do bad "delayed"
        late := late+1
      let low := {req with budget := {req.budget with steps := n}}
      let .ordinary (.rejected .limit _ _) := Entry.Dispatch.start p low | bad "short budget"
  unless (early,late,edits) == (4,5,14) do bad "counts"
  IO.println "Echo minimum 4 exact and 5 delayed arrivals. Rejected 9 short budgets, 14 early returns, 3 absent bodies and 3 larger bounds."
