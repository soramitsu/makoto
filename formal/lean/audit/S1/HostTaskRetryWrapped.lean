import HostTaskRetryFork

/-! The caller can keep its allocation checks around the entire
    service. They cannot intercept the read, a returned loop header
    or the shared copy which starts a worker. -/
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
open Mutex.Accept.Choices (Solo Forced)
variable {minimum slice k : Nat} {base : Mutex.Machine} {w z c : Start}
    {r : Mutex.Table} {xs : List Int}

theorem transparent (no : Constructor.current q = none) (p : Schema.Program)
    (b : Raw.Budget) (o : Heap.Oracle) (base : Mutex.Machine) :
    (Constructor.machine p b o base).dispatch q = base.dispatch q := by
  simp [Constructor.machine,Constructor.driver,Constructor.make,Constructor.fallback,
    Constructor.wrapper,no]

theorem copyClear (copy : sharedCopy w = true) : Constructor.current w = none := by
  unfold sharedCopy at copy
  split at copy <;> try contradiction
  rename_i win rest stack
  simp only [Constructor.current,stack,Option.bind_eq_bind]
  cases get : Raw.machine.fetch win with
  | none => rfl
  | some pair =>
    obtain ⟨stmt,next⟩ := pair
    rw [get] at copy
    change Constructor.instruction stmt = none
    unfold Constructor.instruction
    split
    next =>
      simp only [Option.any_some,EchoShared.instruction] at copy
      split at copy <;> try contradiction
      all_goals rename_i impossible; cases impossible
    rfl

theorem wrapped (initial : 57 ≤ minimum) (renewed : 13 ≤ slice)
    (p : Schema.Program) (n : Nat) (b : Raw.Budget) (o : Heap.Oracle) (base : Mutex.Machine) :
    Moves (sample p n) (Constructor.machine p b o (listener p n minimum slice base)) := by
  intro q again u x got
  rw [transparent (exposed got),listener,choose (valid p n) got]
  exact if_pos ((sampled got).paid initial renewed)

theorem throughFork (initial : 57 ≤ minimum) (renewed : 13 ≤ slice)
    (start : q.ctrl.ticks = 38) (alone : Solo r q) (positive : 0 < k)
    (read : attempts (sample p n) k q = some (xs,u)) (last : sample p n u = some (false,w,x))
    (ok : Cycle.launch p ⟨w.ctrl.ticks+5,n⟩ w = some (⟨0,0,k⟩,z,c))
    (b : Raw.Budget) (o : Heap.Oracle) (base : Mutex.Machine) :
    let m := Constructor.machine p b o (listener p n minimum slice base)
    Retries p n q xs u ∧ w.ctrl.ticks = 57 + 10*k ∧ z.ctrl.ticks = 62 + 10*k ∧
    (store c).locals[0]? = some (number x .I64) ∧
    ∃ t, Forced m r (k+1) (.running t) ∧ t.cells = r.cells ∧ t.tasks.next = r.tasks.next ∧
      ∀ v, Tasks.Step m (.running t) v ↔
        v = .running (resultPool t z c false) ∨ v = .running (resultPool t z c true) := by
  obtain ⟨path,tick,_,copy,t,selection,solo,cells,next⟩ :=
    delivered (valid p n) read last start (wrapped initial renewed p n b o base) alone
  have paid : 62+10*k ≤ allowance minimum slice w := by unfold allowance;omega
  have action := offerAt tick positive copy ok minimum slice base
  rw [if_pos paid] at action
  have row := solo.row ((transparent (copyClear copy) p b o _).trans action)
  have launch := Cycle.launched ok
  obtain ⟨_,_,_,_,y,got,loaded⟩ := launch.child
  have same := Relay.Entry.Socket.loaded (answer (sampled last).status).1
  rw [same] at got
  cases got
  exact ⟨path,tick,by rw [launch.cost,tick];omega,loaded,t,selection,cells,next,
    fun _ => Choices.forkStep row⟩


#print axioms transparent
#print axioms copyClear
#print axioms wrapped
#print axioms throughFork
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener
