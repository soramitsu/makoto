import HostMixedPostLaunch

/-! Check the two actual reads and their continuations, including
    a repeated launch, a denial and worker turns interleaved with
    the parent. Also exercise requests without a successful setup. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root grant inputsAt emptyObs)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo cursor " ++ msg))

private def checkRead (p : Schema.Program) (q : Mutex.Start) (id dst : Nat) : IO Unit := do
  let b := (Entry.recap Clock.packet 38).budget
  let some d := make p b q | bad "constructor"
  let v := registered p b q d id
  let some w := Offset.Answers.queryAt p Clock.packet v | bad "invisible read"
  unless w.site.dst == dst && v.data.next+1 == id do bad "position"
  let m := Clock.renew p Clock.packet 57 15 root.budget
  let .next yes := m.dispatch v | bad "positive answer"
  let .next no := (Constructor.machine p b (fun _ => false) m).dispatch v | bad "negative answer"
  let some (.optional (some _)) := yes.aux dst | bad "missing handle"
  let some (.optional none) := no.aux dst | bad "expected refusal"
  unless yes.data.next == id && no.data.next == id do bad "cursor not advanced"

private def rows (p : Schema.Program) (r : Mutex.Table) : IO Unit := do
  for i in [1:r.tasks.next] do
    let some (.live _ q) := r.tasks.read i | continue
    unless q.data.next == 2 && (Offset.Answers.queryAt p Clock.packet q).isNone do
      bad s!"unexpected query in task {i} at tick {q.ctrl.ticks}"

def main (args : List String) : IO Unit := do
  let [file] := args.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,s,_) := Clock.delivery bs Clock.packet root.budget | bad "delivery"
  checkRead p s.initial 1 9
  checkRead p s.middle 2 14
  for j in [0,1] do
    let a := Offset.packet (fun _ i => i != j) 64 (inputsAt 1)
    if (Clock.setup bs a).isSome then bad "false setup"
    let some (.exit x) := Offset.single bs p a 57 15 root.budget 7 | bad "missing exit"
    unless x == number 2 .U8 do bad "wrong exit"
  let moves := [(1,true),(2,false),(1,false),(2,false),(1,false),(1,false),
    (1,false),(1,false),(1,false),(1,true),(3,false),(1,false),(3,false)]
  let rest := Clock.renew p Clock.packet 57 15 root.budget
  for n in [29,34,57,150] do
    let m := Constructor.machine p (Entry.recap Clock.packet n).budget (fun _ => false) rest
    let mut r := s.before
    rows p r
    for move in moves do
      let some (.running t) := execute m (.running r) [move] | bad s!"schedule at {n} {move.1}"
      rows p t
      r := t
    unless r.tasks.next == 4 && Tasks.Selection.readCell r 2 .atomic 3 ==
      some (EchoCounter.word 3) do bad "unexpected final table"
  IO.println ("Echo detected both original wrapper reads and two unprepared exits. " ++
    "The allocation cursor stayed at 2 across 56 tables and four entry clocks.")
