import HostTaskRetryFork
import HostTaskClockReplay

/-! Lift each diagnosed segment to the clock actually supplied by
    the driver. A limit has no successor along the selected path.
    On success the caller obtains the same execution under every
    allocation oracle, including the original host effects. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start generic)
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {q u : Start}
    {again : Bool} {x : Int} {o : Heap.Oracle} {n : Nat}


open Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Clock (replayAt complete)

variable {minimum slice : Nat} {base : Mutex.Machine}

def supplied (depth minimum slice : Nat) (q : Start) : Raw.Budget :=
  ⟨allowance minimum slice q,depth⟩

theorem replay (e : Entry p n q again u x) (minimum slice : Nat) :
    ∃ f, p.fns[10]? = some f ∧
    runPathAt (supplied n minimum slice q) p f (path q again) q =
      if u.ctrl.ticks ≤ allowance minimum slice q then some u else none := by
  obtain ⟨f,decl,ran⟩ := e.trace
  have start : q.ctrl.ticks ≤ (supplied n minimum slice q).steps :=
    Nat.le_trans (Nat.le_add_right q.ctrl.ticks slice) (Nat.le_max_right _ _)
  exact ⟨f,decl,(replayAt (budget := supplied n minimum slice q) ran rfl start).2⟩

theorem paid (ok : sample p n q = some (again,u,x))
    (enough : u.ctrl.ticks ≤ allowance minimum slice q) (base : Mutex.Machine) :
    let b := supplied n minimum slice q
    (listener p n minimum slice base).dispatch q = .next u ∧
    Passage p b q.ctrl u.ctrl ∧
    ∃ f, p.fns[10]? = some f ∧ runPathAt b p f (path q again) q = some u ∧
      ∀ o, Live Raw.machine (generic o) p f b (path q again).length q.ctrl q.data u.ctrl u.data := by
  obtain ⟨f,decl,ran⟩ := replay (sampled ok) minimum slice
  rw [if_pos enough] at ran
  exact ⟨(choose (valid _ _) ok minimum slice (offer p n minimum slice base)).trans (if_pos enough),
    (complete ran grant).2.2.2.2 (nonempty _ _),f,decl,ran,fun o => (complete ran o).1⟩

theorem cutoff (ok : sample p n q = some (again,u,x))
    (short : allowance minimum slice q < u.ctrl.ticks) (base : Mutex.Machine) :
    (listener p n minimum slice base).dispatch q = .fault .limit ∧
    ∃ f, p.fns[10]? = some f ∧
      runPathAt (supplied n minimum slice q) p f (path q again) q = none := by
  obtain ⟨f,decl,ran⟩ := replay (sampled ok) minimum slice
  rw [if_neg (Nat.not_le.mpr short)] at ran
  exact ⟨(choose (valid _ _) ok minimum slice (offer p n minimum slice base)).trans
    (if_neg (Nat.not_le.mpr short)),f,decl,ran⟩


#print axioms replay
#print axioms paid
#print axioms cutoff
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener
