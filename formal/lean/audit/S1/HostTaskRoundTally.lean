import HostTaskRoundCounter

/-! Record the selected live task and its actual dispatch along
    every running scheduler path. A trace may contain any enabled
    choice of reply, allocation, lock or spawn outcome. -/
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

variable {a : HostBox.Request emptyObs} {xs ys : List (Nat × Mutex.Act)}

inductive Log (m : Mutex.Machine) (r : Mutex.Table) :
    List (Nat × Mutex.Act) → Mutex.Table → Prop where
  | start : Log m r [] r
  | record {t u : Mutex.Table} {i tag : Nat} {q : Mutex.Start} {xs : List (Nat × Mutex.Act)}
      (before : Log m r xs t) (active : t.tasks.read i = some (.live tag q))
      (fire : Tasks.Fire m t i tag (m.dispatch q) (.running u)) :
      Log m r (xs ++ [(i,m.dispatch q)]) u

def tally (xs : List (Nat × Mutex.Act)) : Nat :=
  (xs.map fun x => addCount x.2).sum

theorem Log.reachable (path : Log m r xs t) :
    Tasks.Reachable m (.running r) (.running t) := by
  induction path with
  | start => exact .refl
  | record _ live fire ih => exact .step ih (.schedule live fire)

theorem logExists (path : Tasks.Reachable m (.running r) (.running t)) :
    ∃ xs, Log m r xs t := by
  generalize eq : Tasks.State.running t = last at path
  induction path generalizing t with
  | refl => cases eq; exact ⟨[],.start⟩
  | step prior move ih =>
    subst_vars
    cases move with
    | schedule live fire =>
      obtain ⟨xs,logged⟩ := ih rfl
      exact ⟨_,.record logged live fire⟩

theorem Log.thenRun (first : Log m r xs t) (second : Log m t ys u) :
    Log m r (xs ++ ys) u := by
  induction second with
  | start => simpa using first
  | record _ live fire ih => rw [← List.append_assoc];exact .record ih live fire

theorem tally_append : tally (xs ++ ys) = tally xs + tally ys := by
  simp [tally,List.sum_append]

theorem Log.counter (path : Log (fullDriver p a) r xs t) (initial : Counter r n) :
    Counter t (n + tally xs) := by
  induction path with
  | start => exact initial
  | record _ live fire ih =>
    rw [tally_append,← Nat.add_assoc]
    simp only [tally,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    exact counterFire dispatchCounter rfl fire ih

theorem countedSuffix (path : Tasks.Reachable (fullDriver p a) (.running r) (.running t))
    (initial : Counter r n) : ∃ xs, Log (fullDriver p a) r xs t ∧
      Counter t (n + tally xs) ∧ ∀ ys, Log (fullDriver p a) r ys t →
        residue (n + tally ys) = residue (n + tally xs) := by
  obtain ⟨xs,logged⟩ := logExists path
  refine ⟨xs,logged,logged.counter initial,?_⟩
  intro ys other
  have val := (logged.counter initial).value
  rw [(other.counter initial).value] at val
  exact congrArg Tasks.Cell.value (Option.some.inj val)


#print axioms Log.reachable
#print axioms logExists
#print axioms Log.thenRun
#print axioms tally_append
#print axioms Log.counter
#print axioms countedSuffix
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
