import HostTaskCycleLaunch

/-! Extend the parent only where its previous driver reports
    exhaustion. Launch, conversion, charge and the return to
    the next copy are checked at the current loop index. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Mutex (Start generic)
open Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
variable {p : Schema.Program} {f : Func} {b big : Raw.Budget}
    {q u w : Start} {m : Driver emptyObs} {o : Heap.Oracle}
    {j : Post.Task} {stop final : Post.Config} {ops : List Nat}

open Worker.Joint.Single (cells)

open Again
namespace Cycle
variable {x : Int} {c t : Start} {worker : Raw.Budget} {r : Mutex.Table}

variable {s : Stamp} {yes : Bool} {d : Increment} {a : Mutex.Act}

def pending (q : Start) : Bool :=
  let v := (store q).locals
  match v[40]?,v[43]? with
  | some (Raw.Full.Value.node (.number x .I64) []),some prev =>
    counted q && Raw.Data.inRange .I64 x && v[40]? == v[41]? &&
      match prev with
      | .node .hole [] => true
      | .node (.number y .U64) [] => Raw.Data.inRange .U64 y
      | _ => false
  | _,_ => false

def receipt (q : Start) (s : Stamp) : Bool :=
  if s.denied == 0 then [40,41,42,43].all (hole q) else receipts q

def refused (q : Start) (s : Stamp) : Bool :=
  (q.aux 37).isNone && receipt q s &&
    match q.aux 38 with
    | some (.record 3 []) => true
    | _ => false

def extra (p : Schema.Program) (b : Raw.Budget) (q : Start) : Option Mutex.Act := do
  guard ((q.aux 1).isNone && decide (69 < q.ctrl.ticks) && spent Raw.machine root.budget q.ctrl)
  if sharedCopy q then
    let (_,u,c) ← launch p b q
    return .spawn 14 c (Mutex.Accept.back u)
  else if atPC q == 55 then
    let (_,_,u) ← consume p b q
    return .next u
  else if atPC q == 64 then
    guard (pending q)
    let _ ← clock q 12 1
    return .next (← nextCopy p b q)
  else
    let s ← clock q 9 0
    if Post.finished (some s.fresh) q.ctrl && snapshot q s then
      return .next (← nextCopy p b q)
    else
      guard (Post.finished none q.ctrl && refused q s)
      let d ← recharge p b q
      return .atomic 2 3 (EchoCounter.op .failed d.resume)

def driver (p : Schema.Program) (o : Heap.Oracle) (b worker : Raw.Budget) : Mutex.Machine :=
  {Again.system p o b worker with
    dispatch := fun q => (extra p b q).getD ((Again.system p o b worker).dispatch q)}

theorem taken (ok : extra p b q = some a) : (driver p o b worker).dispatch q = a := by
  simp [driver,ok]

theorem still (no : extra p b q = none) :
    (driver p o b worker).dispatch q = (Again.system p o b worker).dispatch q := by
  simp [driver,no]

theorem exhausted (ok : extra p b q = some a) :
    (Again.system p o b worker).dispatch q = .fault .limit := by
  obtain ⟨_,guarded,_⟩ := Option.bind_eq_some_iff.mp ok
  simp only [Calls.guarded,Bool.and_eq_true,Option.isNone_iff_eq_none,decide_eq_true_eq] at guarded
  obtain ⟨⟨empty,late⟩,hit⟩ := guarded
  have ne : q.ctrl.ticks ≠ root.budget.steps := by
    change q.ctrl.ticks ≠ 64
    omega
  have different : q.ctrl.ticks ≠ 69 := by omega
  have no : handles q = false := by
    unfold handles
    cases Again.selection q <;> simp [ne,different]
  have old : attempt p b q = none := by simp [attempt,no,guard]
  rw [retained old]
  simp [Relay.Entry.Socket.action,empty,hit]

inductive Turn (p : Schema.Program) (b : Raw.Budget) (q : Start) : Mutex.Act → Prop where
  | offer {st caller kid} (ready : Launch p b q st caller kid) :
      Turn p b q (.spawn 14 kid (Mutex.Accept.back caller))
  | finish {st choice caller} (released : Consumed p b q st choice caller) :
      Turn p b q (.next caller)
  | granted {st dest} (stamp : clock q 9 0 = some st)
      (live : (Post.finished (some st.fresh) q.ctrl && snapshot q st) = true)
      (loop : nextCopy p b q = some dest) : Turn p b q (.next dest)
  | denied {st inc} (stamp : clock q 9 0 = some st)
      (live : (Post.finished none q.ctrl && refused q st) = true)
      (increment : Charge p b q inc) : Turn p b q (.atomic 2 3 (EchoCounter.op .failed inc.resume))
  | counted {st dest} (paid : pending q = true) (stamp : clock q 12 1 = some st)
      (loop : nextCopy p b q = some dest) : Turn p b q (.next dest)

theorem turn (ok : extra p b q = some a) : Turn p b q a := by
  simp only [extra,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at ok
  obtain ⟨_,_,ok⟩ := ok
  split at ok
  · obtain ⟨⟨_,_,_⟩,good,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact .offer (launched good)
  split at ok
  · obtain ⟨⟨_,_,_⟩,done,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact .finish (consumed done)
  split at ok
  · simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,paid,_,stamp,_,loop,rfl⟩ := ok
    exact .counted paid stamp loop
  obtain ⟨_,stamp,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · rename_i live
    obtain ⟨_,loop,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact .granted stamp live loop
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,live,_,good,rfl⟩ := ok
  exact .denied stamp live (charged good)

theorem Turn.tracked (h : Turn p b q a) : OnReplies p b m q a := by
  cases h with
  | offer ready => exact ready.fork ⟨Nat.le_refl _,Nat.le_refl _⟩
  | finish done => exact done.progress
  | granted _ _ loop => exact nextPassage loop
  | denied _ _ inc => exact fun _ => inc.progress
  | counted _ _ loop => exact nextPassage loop

theorem followsCycles (base : Contains big root.budget) (service : Contains big worker)
    (parent : Contains big b) (p : Schema.Program) (inv : Contract emptyObs) (o : Heap.Oracle) :
    Follows p big inv (driver p o b worker) := by
  intro tag q apart frame src first wrapper oracle
  cases hit : extra p b q with
  | none => rw [still hit];exact Again.replies base service parent
  | some a => rw [taken hit];exact liftPath parent (turn hit).tracked

#print axioms taken
#print axioms still
#print axioms exhausted
#print axioms turn
#print axioms Turn.tracked
#print axioms followsCycles
end Cycle
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
