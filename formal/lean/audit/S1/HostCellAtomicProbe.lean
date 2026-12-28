import HostCellCounterCode

/-! Exercise both choices of the allocation oracle and a nontrivial
    starting pool. The store is prepared for the decoded entry and
    the control and existing mutex are supplied at site 18. -/
open Makoto.S1 Raw.Full HostLive HostLive.StaticFlow.CellStep
set_option autoImplicit false
set_option maxRecDepth 8192

namespace Makoto.S1.HostLive.StaticFlow.CellStep

/-- The address-free setup projection observes the same cursor and
    optional counter handle as the disjoint task frame. -/
theorem counterProjected {obs : Machine.Obs} (q : Node obs) (o : Heap.Oracle)
    (ctrl next : Raw.Config Raw.Window) (cell counterTag : Nat) (m : SharedCells.Handle) :
    let a := EchoShared.counter cell counterTag
    let t := counterResult o q ctrl next cell counterTag
    EchoShared.advance o m a q.data.next [(13,some a),(12,some m)] (.take 19 14 33 13) =
      some (t.data.next,.more [(14,SharedCells.give o q.data.next a),(12,some m)]) ∧
    t.aux 14 = some (.optional ((SharedCells.give o q.data.next a).map SharedCells.wrapped)) := by
  cases bit : o q.data.next <;> simp [counterResult,published,register,setSlot,SharedCells.give,bit,
    EchoShared.advance,EchoShared.get,EchoShared.remove,Heap.run,guard]

end Makoto.S1.HostLive.StaticFlow.CellStep

private def failCase {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def obs : Machine.Obs := fun _ _ => []
private def budget : Raw.Budget := ⟨39,3⟩
private def node (p : Schema.Program) (code : Raw.Block) (n : Nat) : Option (Node obs) := do
  let f ← p.fns[10]?
  let s ← Calls.prepare p f []
  let calls := Calls.boot f 10 s budget
  let host : Machine.Memory obs :=
    ⟨calls,Effects.World.finite [],fun _ a => Host.fallback obs a.call a.initial⟩
  return ⟨counterAt code 13 37,⟨host,n,[9,11,13]⟩,
    setSlot (fun _ => none) 12 (some (.shared (.mutex 1)))⟩

private def prior (q : Node obs) (others : Nat) : Pool obs :=
  let empty : Tasks.Table (Tasks.Cell Raw.Full.Value) := .empty
  let head := empty.push ⟨.mutex,2,EchoLock.stats 7 6⟩
  let cells := (List.range others).foldl (fun r i =>
    r.push ⟨.atomic,3,EchoCounter.word i⟩) head
  ⟨(Tasks.Table.empty.push (.live 10 q)).push (.done 14 Raw.Full.unit),cells⟩

private def fallback : Driver obs := ⟨fun _ => .fault .invalid,fun _ => AtomicWords.add⟩

private def replay (p : Schema.Program) (q : Node obs) (others tag : Nat) (choice : Bool) : IO Unit := do
  let o : Heap.Oracle := fun n => if n = q.data.next then choice else !choice
  let d := withCounter p budget o tag fallback
  let r := prior q others
  let id := r.cells.next
  let some (ctrl,next) := counterPath p budget q | failCase "counter path not accepted"
  unless counterFrame p q && ctrl.ticks == 38 && next.ticks == 39 do failCase "wrong ticks"
  let some mid := Tasks.Selection.select d r 1 {} | failCase "constructor failed"
  let some (.live 10 made) := mid.tasks.read 1 | failCase "lost task"
  let some (.atomic handle) := made.aux 13 | failCase "missing raw handle"
  unless handle == id && made.data.next == q.data.next do failCase "wrong identity or cursor"
  let some done := Tasks.Selection.select d mid 1 {} | failCase "wrapper failed"
  let some (.live 10 out) := done.tasks.read 1 | failCase "missing parent"
  let some (.done 14 v) := done.tasks.read 2 | failCase "lost completed worker"
  let some ⟨.mutex,2,stats⟩ := done.cells.read 1 | failCase "lost mutex"
  let some ⟨.atomic,ty,x⟩ := done.cells.read id | failCase "missing or wrong cell"
  let some (.shared (.mutex 1)) := out.aux 12 | failCase "lost mutex reference"
  let some (.optional payload) := out.aux 14 | failCase "missing wrapper reply"
  let [.block after] := out.ctrl.live.stack | failCase "unexpected continuation"
  let some (stmt,_) := Raw.machine.fetch after | failCase "missing next operation"
  let result := match payload with
    | some (.shared (.atomic j)) => choice && j == id
    | none => !choice
    | _ => false
  unless result && out.ctrl.ticks == 39 && after.pc == 15 && stmt.site == 20 &&
      v == Raw.Full.unit && ty == tag && x == EchoCounter.word 0 && stats == EchoLock.stats 7 6 &&
      done.cells.next == id+1 && out.data.next == q.data.next+1 && out.data.stock == q.data.stock &&
      out.data.host.world.history.isEmpty && (out.aux 13).isNone &&
      (store out).locals == (store q).locals &&
      BoxOracle.grants o out.data.next == BoxOracle.grants o q.data.next + (if choice then 1 else 0) do
    failCase "incorrect allocation result"

private def mutations (p : Schema.Program) (code : Raw.Block) (q : Node obs) : IO Nat := do
  let some f := p.fns[10]? | failCase "missing entry"
  let some g := p.fns[23]? | failCase "missing constructor"
  let some h := p.fns[33]? | failCase "missing allocator"
  let some first := code[13]? | failCase "missing site 18"
  let some second := code[14]? | failCase "missing site 19"
  let change := fun (i : Nat) (s : Schema.Stmt) =>
    {p with fns := p.fns.set 10 {f with body := some (code.set i s)}}
  let shifted := change 13 {first with site := 17}
  let nonzero := change 13 {first with kind := .Call (some 13) (.Fn 23) [.Value (.Const (.Int "1" .U64))] []}
  let copied := change 14 {second with kind := .Call (some 14) (.Fn 33) [.Value (.Copy 13)] []}
  let noThread := {p with fns := p.fns.set 23 {g with effects := []}}
  let wrong := {p with fns := p.fns.set 33 {h with intrinsic := some (.Heap .SharedClone)}}
  let bad := [shifted,nonzero,copied,noThread,wrong]
  unless bad.all fun a => (counterCode a).isNone do failCase "bad code accepted"
  let used := fun (i : Nat) => {q with aux := setSlot q.aux i (some (.atomic 4))}
  let malformed := [used 13,used 14,{q with ctrl := counterAt code 14 37},
    {q with ctrl := counterAt code 13 38}]
  unless malformed.all fun a => (counterPath p budget a).isNone do failCase "bad state accepted"
  let blank := register q (counterAt code 14 38) 0
  unless (counterAct p budget (fun _ => true) blank 3).isNone do failCase "accepted zero identity"
  return bad.length + malformed.length + 1

def main (args : List String) : IO Unit := do
  let [path] := args | failCase "expected echo.json"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := EchoLock.decode bs | failCase "invalid Core"
  let some code := counterCode p | failCase "wrong atomic code"
  let some initial := node p code 0 | failCase "invalid entry"
  let controls ← mutations p code initial
  let mut runs := 0
  for n in [0,1,7] do
    let some q := node p code n | failCase "invalid node"
    for (others,tag) in [(0,3),(5,8)] do
      for choice in [false,true] do
        replay p q others tag choice
        runs := runs + 1
  IO.println s!"echo: sites 18-19, {runs} counter runs, {controls} controls"
