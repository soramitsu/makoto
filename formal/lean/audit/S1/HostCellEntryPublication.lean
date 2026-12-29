import HostCellEntryIncoming

/-! The unused suffix of the parent input is arbitrary. Until the
    first service turn it cannot affect the control path. Both early
    returns are terminal in the combined machine. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

namespace Transcript
variable {rs : Machine.Tape obs} {r : Report obs}

open HostReserve.VC.Package.Echo.Parent (emptyObs root inputsAt)
open Mutex.Accept
open Mutex.Accept.Nested.After.Minimum

variable {chain : Mutex.Chain} {x : Report emptyObs} {replies : Race.Tape}
    {m : Mutex.Machine} {tape : Race.Tape}

open Mutex.Accept.Choices (Forced Solo)
variable {w v : Mutex.Start} {d : Request} {wrap : Wrap} {pool : Mutex.Table}
    {kind : Tasks.Kind} {value : Option Raw.Full.Value}

def Published (p : Schema.Program) (chain : Mutex.Chain) (x : Report emptyObs)
    (f : Func) (c : Raw.Config Raw.Window) (t : Store) (o : Heap.Oracle) (replies : Race.Tape) :=
  let rs := unused replies x.log
  let a := input o replies
  let q := later chain.first.before rs
  Opening p a q f c t ∧ Inventory a f t q.data ∧
  ∀ m tape,
    let rel := run p f o m tape
    let start := (6,origin a f c t)
    if o 0 && o 1 then
      ∃ r, Joined.Fixed rel 38 start (0,.jobs (.running r)) ∧
        Solo r (later (chain.success o) rs) ∧ r.cells = (chain.finished o).cells ∧ r.tasks.next = 2
    else
      let n := if o 0 then 38 else 35
      Joined.Fixed rel n start (destination o) ∧ Joined.Finishes rel (destination o) n start

theorem closedExit {j : Nat} {v : Raw.Full.Value} :
    ∀ z, ¬ run p f o m tape (j,.jobs (.exit v)) z := by
  intro z go
  cases go with
  | service move => cases move
  | setup move => cases move

theorem publication (ok : inspected bs = some (p,chain,x)) (same : agrees replies x.log)
    (slot : p.fns[10]? = some f) (start : Raw.beginAt Raw.machine p 10 = some c)
    (frame : Calls.prepare p f [] = some t) (o : Heap.Oracle) :
    Published p chain x f c t o replies := by
  obtain ⟨entry,listenOk⟩ := inspectSound ok
  simp only [qualify,Joined.timedVerify,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at entry
  obtain ⟨_,_,⟨prog,_,accepted,_,len,rfl,rfl⟩,_,checked,rfl,rfl⟩ := entry
  obtain ⟨dec,_,verified,_⟩ := Joined.extract accepted
  have base := (exactOpening (o := o) dec checked verified len slot start frame).1
  have first := fun m tape => arbitrarySuffix (m := m) (tape := tape) listenOk same base
  have opening := (first (Race.system prog replies o) replies).1
  refine ⟨opening,opening.owners,?_⟩
  intro m tape
  have before := (first m tape).2
  have setupSteps := chosen (Mutex.joined (Joined.assembled dec)) checked o m (unused replies x.log)
  dsimp only [OutcomeAt] at setupSteps ⊢
  split at setupSteps
  · rename_i grants
    rw [if_pos grants]
    obtain ⟨r,trace,body⟩ := setupSteps
    exact ⟨r,before.append (fixedSetup trace 0),body⟩
  · rename_i denied
    rw [if_neg denied]
    simp only [destination,Decision.verdict,if_neg denied]
    cases one : o 0
    · simp only [one,Bool.false_eq_true,ite_false] at setupSteps ⊢
      have done := before.append (fixedSetup setupSteps 3)
      exact ⟨done,done.finish (k := 0) (.done closedExit)⟩
    · simp only [one,ite_true] at setupSteps ⊢
      have done := before.append (fixedSetup setupSteps 0)
      exact ⟨done,done.finish (k := 0) (.done closedExit)⟩

#print axioms closedExit
#print axioms publication
end Transcript
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
