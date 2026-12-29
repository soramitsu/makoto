import HostCellEntryRetape

/-! Transfer the released postcondition to every matching startup.
    Bound the rest of each running schedule as well as its prefix.
    Two grants can exhaust the clock. A denial instead exits with 2. -/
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

def Deadline [Meaning] (p : Schema.Program) (f : Func) (c : Raw.Config Raw.Window)
    (t : Store) (o : Heap.Oracle) (replies : Race.Tape) : Prop :=
  ∀ m tape,
    let rel := run p f o m tape
    ∀ k y, Joined.Path rel (6,origin (input o replies) f c t) k y →
      (∃ j, k+j ≤ 32 + Race.turns o ∧ Joined.Path rel y j (destination o)) ∧
      ((∀ z, ¬rel y z) ↔ y = destination o) ∧ y.2 ≠ .refused ∧
      (∀ why, y.2 = .jobs (.fault why) → why = .limit ∧ (o 0 && o 1) = true) ∧
      (∀ v, y.2 = .jobs (.exit v) → v = number 2 .U8 ∧ (o 0 && o 1) = false ∧
        ∀ store, Promises p f [] store v)

theorem fromFinishes [Meaning] (base : ∀ m tape, Bounded p f c t o m tape)
    (done : ∀ m tape, Joined.Finishes (run p f o m tape) (destination o) (32 + Race.turns o)
      (6,origin (input o replies) f c t)) : Deadline p f c t o replies := by
  intro m tape rel k y path
  obtain ⟨le,remaining⟩ := Joined.residual (done m tape) path
  obtain ⟨⟨j,more⟩,stop⟩ := Joined.terminal remaining
  have bound := (Joined.residual remaining more).1
  obtain ⟨n,endPath⟩ := (base m tape 0 _ .here).2.2.2.1
  obtain ⟨_,_,valid,_,_,failure,result⟩ := base m tape n _ endPath
  have closed (no : ∀ n z u, y.2 ≠ .core n z u)
      (jobs : ∀ a, y.2 ≠ .jobs (.running a)) : y = destination o := by
    apply stop.mp
    rintro _ next
    cases next with
    | core => exact no _ _ _ rfl
    | setup move => cases move; exact jobs _ rfl
    | service move => cases move; exact jobs _ rfl
  refine ⟨⟨j,by omega,more⟩,stop,?_,?_,?_⟩
  · intro bad
    rw [closed (by simp [bad]) (by simp [bad])] at bad
    exact valid bad
  · intro why bad
    rw [closed (by simp [bad]) (by simp [bad])] at bad
    exact failure why bad
  · intro v ok
    rw [closed (by simp [ok]) (by simp [ok])] at ok
    exact result v ok

theorem preserves [Meaning] (base : ∀ m tape, Bounded p f c t o m tape)
    (new : CompleteRun p chain f c t o replies) : Deadline p f c t o replies :=
  fromFinishes base (fun m tape => (new.2.2 m tape).2)

theorem scheduledEntry (ok : inspected bs = some (p,chain,x)) :
    (∀ u, Raw.Represents bs u ↔ u = p) ∧ EchoProgram.Release p ∧
    Related x (inputsAt 1) ∧ (∃ model, Follows p model) ∧
    ∀ model, Follows p model → @Joined.Ordinary model p ∧
      ∃ f c t, @Joined.Execution model p chain f c t ∧
      ∀ replies, Related x replies → ∀ o, CompleteRun p chain f c t o replies ∧
        @Deadline model p f c t o replies := by
  obtain ⟨entry,listenOk⟩ := inspectSound ok
  obtain ⟨unique,questions,model,all⟩ := release entry
  refine ⟨unique,questions,(recordedEntry listenOk).2.2.2,model,?_⟩
  intro meaning law
  letI : Meaning := meaning
  obtain ⟨ordinary,f,c,t,execution,base⟩ := all meaning law
  refine ⟨ordinary,f,c,t,execution,?_⟩
  intro replies same o
  have main := execution.contract
  have actual := full ok same main.slot main.first main.frame o
  exact ⟨actual,preserves (base o).2 actual⟩

#print axioms fromFinishes
#print axioms preserves
#print axioms scheduledEntry
end Transcript
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
