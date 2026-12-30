import HostTaskRoundSuffix

/-! A worker carries the mutex in its first auxiliary slot. Even
    preempting constructors, option branches and the early accept
    adapter cannot consume or overwrite that slot. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Cycle (Stamp)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {m : Mutex.Machine} {r t u : Mutex.Table}
    {i j tag : Nat} {q w : Mutex.Start} {s : Stamp}
    {a : HostBox.Request emptyObs} {ds : Schedule}

variable {b : Raw.Budget} {o : Heap.Oracle} {kind : Tasks.Kind}
    {frame after : Makoto.S1.Frame} {src dst site : Nat}

def OwnsMutex (q : Mutex.Start) : Prop :=
  ∃ id, q.aux 1 = some (.shared (.mutex id))

theorem OwnsMutex.notFree (held : OwnsMutex q) (blank : hole q dst = true) : 1 ≠ dst := by
  obtain ⟨id,handle⟩ := held
  intro eq
  rw [← eq] at blank
  simp [hole,handle] at blank

theorem OwnsMutex.made {d : Request} (held : OwnsMutex q)
    (ok : make p b q = some d) (i : Nat) : OwnsMutex (registered p b q d i) := by
  obtain ⟨_,_,called,_⟩ := (prepared ok).source
  have ne := held.notFree called.free
  obtain ⟨id,h⟩ := held
  exact ⟨id,by simp [registered,setSlot,ne,h]⟩

theorem OwnsMutex.wrapped {x : Wrap} (held : OwnsMutex q)
    (ok : wrapper p b q = some x) : OwnsMutex (result p b q x o) := by
  obtain ⟨_,_,_,_,called,_⟩ := (verified ok).call
  have ne := held.notFree called.free
  obtain ⟨id,h⟩ := held
  have source : 1 ≠ x.src := by
    intro eq
    have prior := (verified ok).prior
    rw [← eq,h] at prior
    cases kind : x.cell.kind <;> simp [SharedCells.raw,kind] at prior
  exact ⟨id,by simp [result,published,setSlot,ne,source,h]⟩

theorem shifted (read : moveFrame frame site dst src = some after)
    (fromSlot : 1 ≠ src) (toSlot : 1 ≠ dst) : after 1 = frame 1 := by
  cases take : Makoto.S1.operand frame (.move src) with
  | none =>
    simp only [moveFrame,execute,Makoto.S1.eval,Makoto.S1.need,take] at read
    contradiction
  | some pair =>
    obtain ⟨v,u⟩ := pair
    have moved := (move_consumes take).2 1 fromSlot
    have eq : some (setSlot u dst (some v)) = some after := by
      rw [← read]
      simp only [moveFrame,execute,Makoto.S1.eval,Makoto.S1.need,take]
      rfl
    cases eq
    exact (if_neg toSlot).trans moved

theorem sameSlot (ok : unwrap p b q kind = some (w,none)) : w.aux 1 = q.aux 1 := by
  simp only [unwrap,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
  obtain ⟨_,_,v,u,read,ok⟩ := ok
  split at ok
  · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨_,_,t,install,_,_,_,_,_,_,_,first,_,second,rfl,_⟩ := ok
    have low : 2 ≤ optionSlot kind := by cases kind <;> decide
    rw [Switch.install,if_neg (by simp [Switch.targets])] at install
    have original := (move_consumes read).2 1 (by omega)
    have before := Switch.unbound (i := 1) install (by simp [Switch.targets])
    exact (shifted second (by omega) (by omega)).trans
      ((shifted first (by omega) (by omega)).trans (before.trans original))
  simp only [Option.bind_eq_some_iff,Option.pure_def] at ok
  obtain ⟨_,_,_,_,_,_,ok⟩ := ok
  cases kind <;> simp [Option.bind_eq_some_iff] at ok

theorem runPathSlot {f : Func} {xs : List Nat} (ran : Mutex.Accept.runPathAt b p f xs q = some w) :
    w.aux = q.aux := by
  induction xs generalizing q with
  | nil => cases ran; rfl
  | cons i xs ih =>
    rw [Mutex.Accept.runPathAt] at ran
    obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    split at ran <;> try contradiction
    obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    have afterPath := ih ran
    exact afterPath

theorem admissionSlot (ok : Growth.admission p q = some w) : w.aux = q.aux := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,steps⟩ := Growth.admitted ok
  exact runPathSlot steps.checked.1

#print axioms OwnsMutex.notFree
#print axioms OwnsMutex.made
#print axioms OwnsMutex.wrapped
#print axioms shifted
#print axioms sameSlot
#print axioms runPathSlot
#print axioms admissionSlot

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
