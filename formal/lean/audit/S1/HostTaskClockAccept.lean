import HostTaskClockReplay

/-! On the ordinary parent segment after the two allocations, a fully
    paid batch is executed at the supplied clock and a short batch has
    no ordinary successor. The diagnostic never supplies the step. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (root grant emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {q : Mutex.Start} {d : Request}
    {rest : Mutex.Machine} {why : Raw.Full.Fault} {drivers : Drivers}

open Mutex.Accept
open Relay.Entry.Socket (decidePath)
variable {a : HostBox.Request emptyObs} {worker b : Raw.Budget}
    {u : Mutex.Start} {f : Func} {xs : List Nat}

structure Admission (p : Schema.Program) (a : HostBox.Request emptyObs)
    (q u : Mutex.Start) : Prop where
  grantPath : Growth.admission p q = some u
  depth : a.budget.depth = root.budget.depth
  clock : q.ctrl.ticks ≤ a.budget.steps
  noMake : make p a.budget q = none
  noWrap : wrapper p a.budget q = none
  left : q.aux 9 = none
  right : q.aux 14 = none

theorem Admission.trace (h : Admission p a q u) :
    ∃ f xs x z, p.fns[10]? = some f ∧ xs ≠ [] ∧
      decidePath p f q = some (xs,u,.grant x z) ∧
      runPathAt a.budget p f xs q =
        if u.ctrl.ticks ≤ a.budget.steps then some u else none := by
  obtain ⟨_,_,_,f,xs,x,z,slot,ne,read,ran⟩ := Growth.admitted h.grantPath
  exact ⟨f,xs,x,z,slot,ne,read,(replayAt ran.checked.1 h.depth h.clock).2⟩

theorem Admission.decision (h : Admission p a q u) (worker : Raw.Budget) :
    (checkedMachine p a worker).dispatch q =
      (bound a.budget q u.ctrl.ticks (.next u)).action := by
  have fid := (Growth.admitted h.grantPath).1
  simp only [checkedMachine,machine,driver,fallback,h.noMake,h.noWrap,checkedTail,
    classify,fid,bne_self_eq_false,Bool.false_eq_true,ite_false,h.left,h.right,
    Option.isSome_none,Rounds.workerTail,Echo.choices,Growth.connected,h.grantPath,ordinary]
  cases room : spent Raw.machine a.budget q.ctrl <;> simp [publication,bound,room]

theorem unspentHead (ran : runPathAt b p f xs q = some u) (ne : xs ≠ []) :
    spent Raw.machine b q.ctrl = false := by
  cases xs with
  | nil => contradiction
  | cons =>
    rw [runPathAt] at ran
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Bool.and_eq_true,Bool.not_eq_true'] at ran
    exact ran.choose_spec.1.2

theorem Admission.accepted (h : Admission p a q u) (paid : u.ctrl.ticks ≤ a.budget.steps)
    (worker : Raw.Budget) :
    (checkedMachine p a worker).dispatch q = .next u ∧
    Passage p a.budget q.ctrl u.ctrl ∧
    u.aux = q.aux ∧ u.data.next = q.data.next ∧ u.data.stock = q.data.stock ∧
    ∃ f xs x z, p.fns[10]? = some f ∧ xs ≠ [] ∧
      decidePath p f q = some (xs,u,.grant x z) ∧
      runPathAt a.budget p f xs q = some u ∧
      Live Raw.machine (Mutex.generic a.oracle) p f a.budget xs.length
        q.ctrl q.data u.ctrl u.data := by
  obtain ⟨f,xs,x,z,slot,ne,read,ran⟩ := h.trace
  rw [if_pos paid] at ran
  obtain ⟨live,aux,cursor,stock,path⟩ := complete ran a.oracle
  refine ⟨?_,path ne,aux,cursor,stock,f,xs,x,z,slot,ne,read,ran,live⟩
  rw [h.decision]
  simp [bound,unspentHead ran ne,Nat.not_lt_of_le paid,Decision.action]

theorem Admission.refused (h : Admission p a q u) (short : a.budget.steps < u.ctrl.ticks)
    (worker : Raw.Budget) :
    (checkedMachine p a worker).dispatch q = .fault .limit ∧
    ∃ f xs x z, p.fns[10]? = some f ∧ xs ≠ [] ∧
      decidePath p f q = some (xs,u,.grant x z) ∧ runPathAt a.budget p f xs q = none := by
  obtain ⟨f,xs,x,z,slot,ne,read,ran⟩ := h.trace
  rw [if_neg (Nat.not_le_of_gt short)] at ran
  refine ⟨?_,f,xs,x,z,slot,ne,read,ran⟩
  rw [h.decision]
  cases room : spent Raw.machine a.budget q.ctrl <;>
    simp [bound,room,short,Decision.action]

#print axioms Admission.trace
#print axioms Admission.decision
#print axioms unspentHead
#print axioms Admission.accepted
#print axioms Admission.refused
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
