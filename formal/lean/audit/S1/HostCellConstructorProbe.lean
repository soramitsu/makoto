import HostCellConstructorService
import HostCellConstructorPolicy

/-! Exercise the general path with unrelated fresh identifiers,
    relabelled calls and each allocation reply. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root grant)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo constructor " ++ msg))

private def loan (q : Mutex.Start) (i : Nat) : Mutex.Start :=
  let calls := q.data.host.calls
  let live := {calls.live with views := i :: calls.live.views}
  {q with data := {q.data with host := {q.data.host with calls := {calls with live}}}}

private def edit (q : Mutex.Start) (f : Schema.Stmt → Schema.Stmt) : IO Mutex.Start := do
  let .block w :: tail := q.ctrl.live.stack | bad "block"
  let some st := w.body[w.pc]? | bad "head"
  let cursor := {w with body := w.body.set w.pc (f st)}
  return {q with ctrl := {q.ctrl with live := {q.ctrl.live with stack := .block cursor :: tail}}}

private def test (p : Schema.Program) (q : Mutex.Start) (id : Nat) : IO Unit := do
  let some j := current q | bad "site"
  let some g := p.fns[j.fid]? | bad "target"
  let some d := make p root.budget q | bad "constructor"
  let first := registered p root.budget q d id
  let some x := wrapper p root.budget first | bad "wrapper"
  let some w := p.fns[x.site.fid]? | bad "wrapper callee"
  let some rep := scan p root.budget q d | bad "representative"
  let some f := p.fns[q.data.host.calls.live.fid]? | bad "caller"
  let some src := f.locals[x.src]? | bad "source"
  let some dst := f.locals[x.site.dst]? | bad "destination"
  let some rawCell := first.aux x.src | bad "raw"
  let some (.cell j0 _ t0 false) := readTicket 10 src.ty rawCell | bad "raw right"
  let some yes := (finish p root.budget q d rep id true).aux x.site.dst | bad "missing option"
  let some no := (finish p root.budget q d rep id false).aux x.site.dst | bad "missing refusal"
  let some (.cell j1 _ t1 false) := readTicket 10 dst.ty yes | bad "shared right"
  unless j0 == id && j1 == id && t0 == d.cell.tag && t1 == d.cell.tag &&
      (readTicket 10 dst.ty no).isNone do bad "right transfer"
  let shifted ← edit q (fun st => ⟨st.kind,j.pos+300,st.span⟩)
  let some moved := make p root.budget shifted | bad "moved call"
  unless moved.atSite.pos == j.pos+300 && x.cell.id == id && x.src == j.dst do bad "identity"
  let noTarget ← edit q (fun st => ⟨.Call (some j.dst) (.Fn p.fns.length) [.Value j.arg] [],j.pos,st.span⟩)
  unless (make p root.budget noTarget).isNone &&
      (make {p with fns := p.fns.set j.fid {g with intrinsic := none}} root.budget q).isNone &&
      (make p {root.budget with steps := q.ctrl.ticks} q).isNone &&
      (make p {root.budget with depth := q.ctrl.saved.length} q).isNone &&
      (make p root.budget (loan q j.dst)).isNone do bad "constructor controls"
  let noHeap := {p with fns := p.fns.set x.site.fid {w with intrinsic := none}}
  unless (scan noHeap root.budget q d).isNone && (wrapper noHeap root.budget first).isNone &&
      (wrapper p {root.budget with steps := first.ctrl.ticks} first).isNone &&
      (wrapper p root.budget (loan first j.dst)).isNone &&
      (wrapper p root.budget {first with aux := setSlot first.aux j.dst none}).isNone &&
      (wrapper p root.budget (registered p root.budget q d 0)).isNone do bad "wrapper controls"

private def route (p : Schema.Program) (s : Mutex.Chain) (a b : Bool) : IO Unit := do
  let o : Heap.Oracle := fun i => if i = 0 then a else b
  let m := Constructor.Echo.run p o ⟨fun _ => .fault .invalid, fun _ x _ => x⟩
  let mut r := s.firstPool
  for _ in List.range (if a then (if b then 6 else 5) else 2) do
    let some nextPool := Tasks.Selection.select m r 1 {} | bad "selection"
    r := nextPool
  let some (.live 10 q) := r.tasks.read 1 | bad "task"
  unless q.data.next == (if a then 2 else 1) && r.cells.next == q.data.next + 1 do bad "draws"
  if a && b then
    let some (.shared (.mutex 1)) := q.aux 12 | bad "mutex"
    let some (.shared (.atomic 2)) := q.aux 17 | bad "atomic"
    unless q.ctrl.ticks == 38 do bad "success cursor"
  else
    let .ret v := m.dispatch q | bad "denial"
    unless v == number 2 .U8 do bad "status"

private def launch (p : Schema.Program) (s : Mutex.Chain) (order : List Nat) : IO Unit := do
  let mut r := s.firstPool
  for (job,i) in ((List.replicate 8 1) ++ order).zipIdx do
    let m := Constructor.Echo.stage p grant (Mutex.Accept.WorkerTurn.handle p) i
    let some pool := Tasks.Selection.select m r job {grant := true} | bad s!"stage {i}"
    unless pool.tasks.next == (if i < 7 then 2 else 3) do bad "fork"
    if i ≥ 6 then
      unless Tasks.Selection.readCell pool 1 .mutex 2 == some (EchoLock.stats 0 0) &&
          Tasks.Selection.readCell pool 2 .atomic 3 == some (EchoCounter.word (if i == 10 then 1 else 0)) do
        bad s!"registry after {i}"
    if i == 10 then
      let some (.live 14 worker) := r.tasks.read 2 | bad "missing child"
      unless worker.ctrl.live.fid == 7 && worker.ctrl.ticks == 1 do bad "entry"
    r := pool

def main (args : List String) : IO Unit := do
  let [file] := args | bad "expected Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,s) := Mutex.Accept.Decision.inspect bs | bad "setup"
  unless Constructor.Echo.check p s do bad "pair"
  let q := s.first.before
  let t := {store q with locals := (store q).locals.set 7 (EchoLock.stats 0 1)}
  let invalid := {q with data := HostBox.commit q.data ⟨t,q.data.next,q.data.stock⟩}
  let changed ← edit (s.mid grant) (fun st =>
    ⟨.Call (some 13) (.Fn 23) [.Value (.Const (.Int "18446744073709551616" .U64))] [],18,st.span⟩)
  unless (make p root.budget invalid).isNone && (make p root.budget changed).isNone do
    bad "bad payload"
  test p s.first.before 71
  test p (s.mid grant) 103
  for a in [false,true] do
    for b in [false,true] do route p s a b
  launch p s [1,2,2]
  launch p s [2,1,2]
  IO.println "Echo setup: both orders reached the worker with both initial cells at action 11."
  IO.println "Echo rights: both publications retained their cell on grant and lost it on denial."
  IO.println "Echo constructors: 4 schedules, 2 relabelled sites, 24 changed inputs rejected."
