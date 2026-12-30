import HostTaskRoundProvision

/-! Every running suffix preserves ordered in-range statistics
    and increases both fields monotonically. Record the selected node
    and action as well as both fields before and after each turn. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Tasks.Selection (fork readCell readCell_iff)
open Cycle (Stamp)
variable {m : Mutex.Machine} {r t u : Mutex.Table} {yes charge : Bool}
    {q w : Mutex.Start} {s : Stamp} {misses : Nat}

open EchoLock (stats statsValue)
open EchoLock.Record (Word word recValue top)
open Mutex.Accept
variable {a : HostBox.Request emptyObs} {o : Heap.Oracle} {act : Mutex.Act}
    {worker : Raw.Budget} {id tag : Nat} {rx tx x y : Int} {d : Continuous.Lock}
    {call : Tasks.Lock Mutex.Start Raw.Full.Value Raw.Full.Fault}

variable {xs : List (Nat × Mutex.Act)}

inductive Updates (p : Schema.Program) (worker : Raw.Budget) (m : Mutex.Machine)
    (r : Mutex.Table) (rx tx : Int) :
    List (Nat × Mutex.Act) → Mutex.Table → Int → Int → Prop where
  | start : Updates p worker m r rx tx [] r rx tx
  | record {t u : Mutex.Table} {i tag : Nat} {q : Mutex.Start} {x y x' y' : Int}
      {xs : List (Nat × Mutex.Act)}
      (before : Updates p worker m r rx tx xs t x y)
      (active : t.tasks.read i = some (.live tag q))
      (fire : Tasks.Fire m t i tag (m.dispatch q) (.running u))
      (change : Change p worker q x y (m.dispatch q) x' y') :
      Updates p worker m r rx tx (xs ++ [(i,m.dispatch q)]) u x' y'

theorem Log.statistics (path : Log m r xs t)
    (ops : CellOps p worker m) (inv : Statistics r rx tx) :
    ∃ x y, Statistics t x y ∧ rx ≤ x ∧ tx ≤ y ∧ Updates p worker m r rx tx xs t x y := by
  induction path with
  | start => exact ⟨rx,tx,inv,Int.le_refl _,Int.le_refl _,.start⟩
  | record _ live fire ih =>
    obtain ⟨_,_,prior,rxle,txle,trace⟩ := ih
    obtain ⟨_,_,last,xle,yle,event⟩ := statsFire (ops _).1 (ops _).2 fire prior
    exact ⟨_,_,last,Int.le_trans rxle xle,Int.le_trans txle yle,.record trace live fire event⟩

theorem Statistics.preserved (inv : Statistics r rx tx) (ops : CellOps p worker m)
    (path : Tasks.Reachable m (.running r) (.running t)) :
    ∃ x y, Statistics t x y ∧ rx ≤ x ∧ tx ≤ y ∧ y ≤ x ∧
      ∀ log, Log m r log t → Updates p worker m r rx tx log t x y := by
  obtain ⟨_,trace⟩ := logExists path
  obtain ⟨x,y,last,hx,hy,_⟩ := trace.statistics ops inv
  refine ⟨x,y,last,hx,hy,last.limits.2.2,?_⟩
  intro log logged
  obtain ⟨x',y',other,_,_,events⟩ := logged.statistics ops inv
  have same := last.cell.symm.trans other.cell
  simp only [Option.some.injEq,Tasks.Cell.mk.injEq,stats,number,Raw.Full.Value.node.injEq,
    List.cons.injEq] at same
  obtain ⟨rfl,rfl⟩ : x = x' ∧ y = y' := by simpa using same
  exact events


#print axioms Log.statistics
#print axioms Statistics.preserved
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
