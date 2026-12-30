import HostWorkerJointBefore

/-! An unsuccessful depth check witnesses a real reachable state.
    Choose one at minimum distance. Every shorter legal trace still
    has a response for each live task and either a step or an exit. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Finite
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Roster)
open Duration (ListenerRules)
open Listener
open Listener.Configured (activeAt)

variable {p : Schema.Program} {b d : Raw.Budget} {m : Mutex.Machine}
    {s t u : Joint} {i tag n k : Nat} {q w : Start} {ks : List Choice}
    {bs : List UInt8} {a : HostBox.Request emptyObs} {minimum slice : Nat}
    {xs : List Nat} {choice : Choice}

def Earliest (p : Schema.Program) (b d : Raw.Budget) (m : Mutex.Machine) (s : Joint)
    (ks : List Choice) (t : Joint) : Prop :=
  Trace p b d m s ks t ∧ ¬Ready p b d m t ∧
    ∀ plan u, Trace p b d m s plan u → plan.length < ks.length → Ready p b d m u

theorem shortest (origin : Origins p b m) (law : ListenerRules p b m)
    (paid : Paid p b s.pool xs) :
    before p b d m n s = false ↔ ∃ (ks : List Choice) (t : Joint), ks.length < n ∧ Earliest p b d m s ks t := by
  classical
  constructor
  · induction n with
    | zero => intro impossible; contradiction
    | succ n ih =>
      intro fail
      cases prev : before p b d m n s with
      | false =>
        obtain ⟨plan,v,len,first⟩ := ih prev
        exact ⟨plan,v,Nat.lt_succ_of_lt len,first⟩
      | true =>
        have bad : ∃ (plan : List Choice) (v : Joint),
            Trace p b d m s plan v ∧ plan.length < n+1 ∧ ¬Ready p b d m v := by
          apply Classical.byContradiction
          intro no
          have good : before p b d m (n+1) s = true := by
            apply (exactPrefix origin law paid).mpr
            intro plan v run len
            exact Classical.byContradiction fun miss => no ⟨plan,v,run,len,miss⟩
          rw [good] at fail
          contradiction
        obtain ⟨plan,v,run,len,miss⟩ := bad
        exact ⟨plan,v,len,run,miss,fun _ _ path short =>
          (exactPrefix origin law paid).mp prev _ _ path (Nat.lt_of_lt_of_le short
            (Nat.le_of_lt_succ len))⟩
  · rintro ⟨plan,v,len,run,miss,_⟩
    cases eq : before p b d m n s with
    | false => rfl
    | true => exact False.elim (miss ((exactPrefix origin law paid).mp eq _ _ run len))

theorem unbounded (origin : Origins p b m) (law : ListenerRules p b m)
    (paid : Paid p b s.pool xs) :
    (∀ n, before p b d m n s = true) ↔ AllReady p b d m s := by
  constructor
  · intro checked plan v path
    exact (exactPrefix origin law paid).mp (checked (plan.length+1)) plan v path
      (Nat.lt_succ_self _)
  · intro all n
    exact (exactPrefix origin law paid).mpr fun plan v path _ => all plan v path

theorem scheduled (hit : Signal.check bs a minimum slice b d ks = some (p,q,s)) :
    let model := activeAt p a minimum slice b
    (∀ n, before p b d model n s = true) ↔
      ∀ plan v, play p b d model s plan = some v →
        Ready p b d model v ∧ Explained p b d model v ∧ (Stuck p b d model v → Ends p d model v) := by
  dsimp only
  rw [unbounded boundOrigin (Signal.rules hit) (Signal.limits hit).2]
  constructor
  · intro all plan v run
    have ready := all plan v (played boundOrigin run)
    exact ⟨ready,reasons boundOrigin ready,maximal ready⟩
  · exact fun checked plan v run => (checked plan v run.replay).1

#print axioms shortest
#print axioms unbounded
#print axioms scheduled
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Finite
