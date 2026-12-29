import HostCellContinuousPay

/-! The selected worker uses the current mutex payload at firing.
    Exactly one live worker and that mutex change. The resumed caller
    retains its handles, tape, world and unused allocation answers. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

open Nested.After.PostCount (allowance)
open EchoLock (stats)
open EchoLock.Record (recValue)

def dispatch (p : Schema.Program) (total : Raw.Budget) (n : Nat) (w : Start) : Act :=
  match inspect p total n w with
  | some d => .withLock d.request.id 2 (call p total d)
  | none => .fault .invalid

def driver (p : Schema.Program) (total : Raw.Budget) (n : Nat) : Mutex.Machine :=
  ⟨dispatch p total n,fun _ => AtomicWords.add⟩

def publish (a : Table) (i t : Nat) (d : Lock) (new : EchoLock.V) (ticks : Nat) : Table :=
  (a.resume i t (back d ticks)).replaceCell d.request.id (some ⟨.mutex,2,new⟩)

variable {p : Schema.Program} {total : Raw.Budget} {n : Nat} {w : Start} {d : Lock}
    {r s : Int} {i t : Nat} {a : Table} {new : EchoLock.V} {ticks : Nat}

theorem unique {m : Mutex.Machine} (update : Update p total d (stats r s) new ticks)
    (ok : inspect p total n w = some d)
    (old : a.cells.read d.request.id = some ⟨.mutex,2,stats r s⟩) (out : Choices.State) :
    Tasks.Fire m a i t (dispatch p total n w) out ↔
      out = .running (publish a i t d new ticks) := by
  rw [dispatch,ok]
  constructor
  · intro fire
    cases fire with
    | withLock found ran =>
      cases Option.some.inj (found.symm.trans old)
      change pay p (allowance total d.node) d.request (stats r s) = _ at ran
      rw [update.paid] at ran
      cases ran
      rw [resumes]
      rfl
    | lockFault found ran =>
      cases Option.some.inj (found.symm.trans old)
      change pay p (allowance total d.node) d.request (stats r s) = _ at ran
      rw [update.paid] at ran
      contradiction
  · rintro rfl
    unfold publish
    rw [← resumes (p := p) (total := total)]
    exact .withLock (oracle := fun _ => false) old update.paid

theorem selected {m : Mutex.Machine}
    (act : m.dispatch w = dispatch p total n w)
    (ok : inspect p total n w = some d) (live : a.tasks.read i = some (.live t w))
    (old : a.cells.read d.request.id = some ⟨.mutex,2,stats r s⟩)
    (valid : EchoLock.statsValue (stats r s) = true) :
    ∃ x y ticks, let v := recValue r s x y
      let u := publish a i t d v ticks
      d.request.got = EchoLock.Record.word x ∧ d.request.put = EchoLock.Record.word y ∧
      Update p total d (stats r s) v ticks ∧
      Tasks.Step m (.running a) (.running u) ∧
      (∀ out, Choices.Chosen m a i out ↔ out = .running u) ∧
      u.cells.read d.request.id = some ⟨.mutex,2,v⟩ ∧
      u.tasks.read i = some (.live t (back d ticks)) ∧
      (∀ j, j ≠ d.request.id → u.cells.read j = a.cells.read j) ∧
      (∀ j, j ≠ i → u.tasks.read j = a.tasks.read j) := by
  obtain ⟨x,y,cost,got,put,_,_,update⟩ := charged (reached ok) valid
  have fire := unique (i := i) (t := t) (m := m) update ok old
  refine ⟨x,y,cost,got,put,update,?_,?_,?_,?_,?_,?_⟩
  · apply Tasks.Step.schedule live
    rw [act]
    exact (fire _).mpr rfl
  · intro out
    constructor
    · rintro ⟨_,_,read,ran⟩
      cases Option.some.inj (read.symm.trans live)
      rw [act] at ran
      exact (fire _).mp ran
    · intro eq
      exact ⟨_,_,live,by rw [act]; exact (fire _).mpr eq⟩
  · simp [publish,Tasks.Pool.replaceCell,Tasks.Table.put]
  · simp [publish,Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.put]
  · intro j ne; simp [publish,Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.put,ne]
  · intro j ne; simp [publish,Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.put,ne]

#print axioms unique
#print axioms selected

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous
