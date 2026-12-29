import HostCellRaceBound

/-! Replay both allocation denials, both spawn replies and either
    order of a worker action and the parent's final conversion. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Mutex Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Nested.After.Minimum
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo schedule " ++ msg))

private def tape (n : Int) (lf : Bool) : Race.Tape := fun i a =>
  let bytes := if lf then [10] ++ List.replicate 4095 65 else List.replicate 4096 65
  let reply : Host.Reply := if i == 0 then ⟨n,bytes⟩ else ⟨0,[]⟩
  if ok : Host.Admitted emptyObs a.call a.initial reply then ⟨reply,ok⟩
  else Host.fallback emptyObs a.call a.initial

private def follow (m : Mutex.Machine) (r : Mutex.Table) (ids : List Nat) (yes := true) :
    IO Mutex.Table := do
  let mut a := r
  for i in ids do
    let some b := Tasks.Selection.select m a i {grant := yes} | bad s!"task {i} did not advance"
    a := b
  return a

private def denied (p : Schema.Program) (s : Chain) : IO Unit := do
  for one in [false,true] do
    let o := fun i : Nat => i == 0 && one
    let m := Race.system p (tape 1 false) o
    let a ← follow m s.firstPool (List.replicate (Race.turns o - 1) 1)
    let some (.live 10 q) := a.tasks.read 1 | bad "no main"
    let .ret v := m.dispatch q | bad "no exit"
    unless v == Full.number 2 .U8 && Race.turns o == (if one then 6 else 3) do bad "exit code"
  let m := Race.system p (tape 1 false) grant
  let r ← follow m s.firstPool (List.replicate 9 1) false
  let some (.live 10 parent) := r.tasks.read 1 | bad "no parent"
  let .fault .limit := m.dispatch parent | bad "spawn refusal"
  unless (Tasks.Selection.select m r 2 {}).isNone do bad "refused child"

private def reached (p : Schema.Program) (s : Chain) (n : Int) (lf : Bool) : IO Unit := do
  let t := tape n lf
  let m := Race.system p t grant
  let r ← follow m s.firstPool (List.replicate 8 1)
  let a ← follow m r [2]
  let some (.live 14 w) := a.tasks.read 2 | bad "no worker"
  unless (WorkerTurn.first (Positive.withTape w t)).status == n do bad s!"input {n}"
  for ids in [[1,2,2],[2,1,2],[2,2,1]] do
    let u ← follow m r ids
    let some (.live 10 parent) := u.tasks.read 1 | bad "lost parent"
    let .fault .limit := m.dispatch parent | bad "parent cutoff"
    unless (Tasks.Selection.select m u 3 {}).isNone do bad "task three"
    let some (.live 14 q) := u.tasks.read 2 | bad "lost worker"
    if n ≤ 0 then
      let e ← follow m u [2]
      let some (.done 14 v) := e.tasks.read 2 | bad "worker return"
      unless v == Full.unit && Tasks.Selection.readCell e 2 .atomic 3 == some (EchoCounter.word 1) &&
          (Tasks.Selection.select m e 2 {}).isNone do bad "repeated completion"
    else
      unless q.ctrl.ticks == 22 && (Tasks.Selection.select m u 2 {}).isNone do bad "worker continuation"
      let some atParser := Positive.advanceFrame p q | bad "parser"
      let some result := Parser.execute p atParser | bad "parser execution"
      if !lf then
        match result with
        | .returned c _ =>
          unless (n == 1 && c.ticks == 50) || (n == 2 && c.ticks == 63) do bad "parser time"
        | .limit c _ =>
          unless n ≥ 3 && c.ticks == 64 && Raw.Full.place Raw.machine c.live.stack == 11 do
            bad "parser cutoff"
      if !lf && n == 1 then
        let .withLock 1 2 _ := m.dispatch q | bad "lock fault"
      else
        let .fault .limit := m.dispatch q | bad "step limit"

def main (args : List String) : IO Unit := do
  let [file] := args | bad "reviewed Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,s) := Decision.inspect bs | bad "input"
  unless Prefix.verified p do bad "prefix"
  let some f := p.fns[20]? | bad "missing frame"
  for changed in [{f with body := none},{f with locals := []}] do
    if Prefix.inspect {p with fns := p.fns.set 20 changed} then bad "parser edit"
  denied p s
  for n in [-1,0,1,2,3,4096] do reached p s n false
  reached p s 1 true
  IO.println "Echo schedules: 2 allocation denials, both fork replies and 21 worker schedules."
  IO.println "Echo schedules checked parser ticks 50, 63 and 64, two parser edits and 21 absent tasks."
