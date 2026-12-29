import HostTaskClockSetup

/-! Start the actual scheduler from the decoded handoff. The seventh
    selection either reaches the first shared copy or faults at the
    step limit. This result does not remove any scheduler fault. -/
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
variable {a : HostBox.Request emptyObs} {s : Setup} {n : Nat}

theorem Setup.live (s : Setup) :
    s.table.tasks.read 1 = some (.live 10 s.parent) := active _ _ _

theorem Setup.cells (s : Setup) :
    s.table.cells.read 1 = some ⟨.mutex,2,s.mu⟩ ∧
    s.table.cells.read 2 = some ⟨.atomic,3,s.count⟩ ∧ s.table.cells.next = 3 := by
  exact ⟨rfl,rfl,rfl⟩

theorem Ready.entryAt (h : Ready bs p a s) (le : 38 ≤ n) :
    Dispatch.read bs (recap a n) = .handoff s.initial := by
  obtain ⟨f,c,t,opening⟩ := Dispatch.handoff.mp h.start
  have room : s.initial.ctrl.ticks < n := by rw [h.ticks.1]; omega
  simp only [Dispatch.read,EchoLock.decodeExact,h.decoded]
  exact Dispatch.handoff.mpr ⟨f,c,t,recapped (a := recap a 38) opening room⟩

theorem Ready.reached (h : Ready bs p a s) (le : 38 ≤ n) (worker : Raw.Budget) :
    Tasks.Reachable (checkedMachine p (recap a n) worker)
      (Tasks.initial (recap a n).fid s.initial) (.running s.table) := by
  have entryId : (recap a n).fid = 10 := h.entry
  rw [entryId]
  have first := installedAt (r := pool s.initial) (t := s.initial)
    (k := .mutex) (a := recap a 38) (n := n) h.first rfl le worker .refl
  exact installedAt (r := installed (pool s.initial) ⟨.mutex,2,s.mu⟩ s.middle)
    (k := .atomic) (a := recap a 38) (n := n) h.second (active _ _ _) le worker first

theorem Ready.limited (h : Ready bs p a s) (le : 38 ≤ n) (short : n < 57)
    (worker : Raw.Budget) :
    FailedRun bs p (recap a n) (checkedTail p (recap a n) worker) .limit ∧
    ∃ f, p.fns[10]? = some f ∧ runPathAt (recap a n).budget p f sites s.parent = none := by
  have small : (recap a n).budget.steps < s.launch.ctrl.ticks := by rw [h.cost]; exact short
  obtain ⟨failed,f,xs,x,y,slot,_,path,none⟩ := (h.admission le).refused small worker
  obtain ⟨g,_,_,read,hit⟩ := h.selected
  cases Option.some.inj (slot.symm.trans read)
  cases Option.some.inj (path.symm.trans hit)
  exact ⟨failedAction (h.entryAt le) (h.reached le worker) s.live failed,f,slot,none⟩

theorem Ready.launched (h : Ready bs p a s) (paid : 57 ≤ n)
    (worker : Raw.Budget) :
    Tasks.Reachable (checkedMachine p (recap a n) worker)
      (Tasks.initial (recap a n).fid s.initial) (.running (s.table.resume 1 10 s.launch)) ∧
    Passage p (recap a n).budget s.parent.ctrl s.launch.ctrl ∧
    s.launch.aux = s.parent.aux ∧ s.launch.data.next = a.next+2 ∧
    s.launch.data.stock = s.parent.data.stock ∧
    ∃ f, p.fns[10]? = some f ∧
      runPathAt (recap a n).budget p f sites s.parent = some s.launch ∧
      Live Raw.machine (Mutex.generic a.oracle) p f (recap a n).budget 26
        s.parent.ctrl s.parent.data s.launch.ctrl s.launch.data := by
  have le : 38 ≤ n := by omega
  have fits : s.launch.ctrl.ticks ≤ (recap a n).budget.steps := by rw [h.cost];exact paid
  obtain ⟨paidStep,path,aux,cursor,stock,f,xs,x,y,slot,_,trace,ran,live⟩ :=
    (h.admission le).accepted fits worker
  obtain ⟨g,_,_,read,hit⟩ := h.selected
  cases Option.some.inj (slot.symm.trans read)
  cases Option.some.inj (trace.symm.trans hit)
  refine ⟨(h.reached le worker).step (.schedule s.live ?_),path,aux,cursor.trans h.parent.2,
    stock,f,slot,ran,live⟩
  rw [paidStep]
  exact .next

#print axioms Setup.live
#print axioms Setup.cells
#print axioms Ready.entryAt
#print axioms Ready.reached
#print axioms Ready.limited
#print axioms Ready.launched
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
