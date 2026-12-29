import HostTaskGrowthAfter

/-! Compare both residual drivers at the first cut and after the second
    reply. The late grant must have enough time for the checked detach. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC.Package.Echo.Parent (root grant)
open Growth
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo scheduler deadline " ++ msg))

def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := Growth.full bs | bad "replay"
  unless (Growth.verify bs).isSome && (Growth.full (bs ++ [0])).isNone do bad "byte check"
  let .handoff q := Entry.Dispatch.start p Growth.input | bad "handoff"
  for yes in [false,true] do
    let some r := Growth.common p q yes | bad "common pool"
    for allow in [false,true] do
      let some (.running t) := Coverage.execute (current p) (.running r) (more yes allow)
        | bad "second reply"
      let some (.live 10 v) := t.tasks.read 1 | bad "parent"
      if yes then
        let .next u := (fresh p).dispatch v | bad "unhandled caller"
        unless v.ctrl.ticks == 84 && u.ctrl.ticks == 88 && spent Raw.machine Growth.allowance u.ctrl do
          bad "wrong detach clock"
        unless (Cycle.consume p {Growth.allowance with steps := 87} v).isNone do bad "short detach"
        let some (.running last) := Coverage.execute (fresh p) (.running t) [(1,false)]
          | bad "missing detach"
        let some (.live 10 done) := last.tasks.read 1 | bad "missing final parent"
        unless done.ctrl.ticks == 88 && last.tasks.next == t.tasks.next do bad "extra worker"
        let .fault .limit := (fresh p).dispatch done | bad "stepped past deadline"
      else
        unless v.ctrl.ticks == 88 && spent Raw.machine Growth.allowance v.ctrl do bad "limit"
        let .fault .limit := (fresh p).dispatch v | bad "ignored deadline"
  IO.println "Echo replayed 4 second replies from Core, extended 2 premature limits to tick 88 and preserved 2 spent states. Refused altered bytes and 2 stale budgets."
