import HostWorkerJointHeight

/-! Account for every infinite sequence of actual choices. No
    fairness assumption excludes schedules here. Readiness matters
    separately since a deadlock also has no infinite continuation. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Finite
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Roster)
open Duration (ListenerRules)
open Listener
open Listener.Configured (activeAt)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b d high big : Raw.Budget} {m : Mutex.Machine}
    {s t u : Joint} {i tag n k fee : Nat} {q w : Start} {ks : List Choice}
    {bs : List UInt8} {a : HostBox.Request emptyObs} {minimum slice : Nat}
variable {xs : List Nat} {choice : Choice}

def Infinite (p : Schema.Program) (b d : Raw.Budget) (m : Mutex.Machine) (s : Joint) :=
  ∃ states : Nat → Joint, states 0 = s ∧
    ∀ i, ∃ k, step p b d m (states i) k = some (states (i+1))

theorem stops (acc : Acc (Next p b d m) s) : ¬ Infinite p b d m s := by
  induction acc with
  | intro u _ ih =>
    rintro ⟨states,rfl,go⟩
    exact ih (states 1) (go 0) ⟨fun j => states (j+1),rfl,fun i => go (i+1)⟩

theorem endless (bad : ¬ Acc (Next p b d m) s) : Infinite p b d m s := by
  let Bad := {t : Joint // ¬ Acc (Next p b d m) t}
  have extend (x : Bad) : ∃ y : Bad, Next p b d m y.val x.val := by
    apply Classical.byContradiction;intro none
    apply x.property
    constructor
    intro t step
    apply Classical.byContradiction;intro badAt
    exact none ⟨⟨t,badAt⟩,step⟩
  let advance := fun x => Classical.choose (extend x)
  let route := fun j => Nat.rec (motive := fun _ => Bad) ⟨s,bad⟩ (fun _ x => advance x) j
  exact ⟨fun i => (route i).val,rfl,fun i => Classical.choose_spec (extend (route i))⟩

theorem someDepth (origin : Origins p b m) (law : ListenerRules p b m)
    (paid : Paid p b s.pool xs) :
    (∃ n, Tree.finish p b d m n s = true) ↔ AllReady p b d m s ∧ ¬ Infinite p b d m s := by
  constructor
  · rintro ⟨n,pass⟩
    exact ⟨fun ks t run => ((exactBound origin law paid).mp pass ks t run).2,
      stops (finite origin law paid pass)⟩
  rintro ⟨ready,stopping⟩
  apply uniform origin law paid ready
  apply Classical.byContradiction;intro bad
  exact stopping (endless bad)

#print axioms stops
#print axioms endless
#print axioms someDepth
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Finite
