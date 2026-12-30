import HostWorkerJointSearch

/-! An exhausted maximal schedule is impossible. Every maximal
    schedule ends with the actual zero return and both source drops.
    The proof also bounds all nonmaximal schedules. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open Listener
open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Roster freshPool)
open Mutex.Accept.Continuous.Duration (ListenerRules)
variable {m : Mutex.Machine} {s t u : Joint} {w : Start} {d : Raw.Budget}
    {k : Choice} {ks : List Choice} {xs : List Nat}
    {minimum slice : Nat} {a : HostBox.Request HostReserve.VC.Package.Echo.Parent.emptyObs}

def Stuck (p : Schema.Program) (b d : Raw.Budget) (m : Mutex.Machine) (t : Joint) :=
  ∀ k, step p b d m t k = none

def Ends (p : Schema.Program) (d : Raw.Budget) (m : Mutex.Machine) (t : Joint) :=
  Cooperative.Active t.main ∧
    (∃ u c frame, t.pool.tasks.read 1 = some (.live 10 u) ∧ Positive.Ended p d u c frame) ∧
    Tasks.Step m (.running t.pool) (.exit (number 0 .U8))

theorem maximal (ready : Ready p b d m t) (last : Stuck p b d m t) :
    Ends p d m t := by
  rcases ready.2 with closed|⟨k,u,go⟩
  · exact returns closed
  rw [last] at go
  contradiction

theorem extendsToEnd (origin : Origins p b m) (law : ListenerRules p b m)
    (paid : Paid p b s.pool xs) (ok : finish p b d m n s = true) :
    ∃ ks t, play p b d m s ks = some t ∧ Stuck p b d m t ∧ Ends p d m t := by
  induction n generalizing s xs with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨ready,children⟩ := descend origin paid.rows ok
    by_cases last : Stuck p b d m s
    · exact ⟨[],s,rfl,last,maximal ready last⟩
    unfold Stuck at last
    obtain ⟨k,go⟩ := Classical.not_forall.mp last
    obtain ⟨v,adv⟩ := Option.ne_none_iff_exists'.mp go
    have pay := ((taken origin adv).paid law paid).1
    obtain ⟨ks,t,tail,stop,ended⟩ := ih pay (children k v adv)
    exact ⟨k::ks,t,by simp [play,adv,tail],stop,ended⟩

theorem allPrefixes (origin : Origins p b m) (law : ListenerRules p b m)
    (paid : Paid p b s.pool xs) (ok : finish p b d m n s = true)
    (run : play p b d m s ks = some t) :
    ∃ more u, play p b d m t more = some u ∧ Stuck p b d m u ∧ Ends p d m u := by
  induction ks generalizing s xs n with
  | nil =>
    cases run
    exact extendsToEnd origin law paid ok
  | cons k ks ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨v,adv,tail⟩ := Option.bind_eq_some_iff.mp run
      exact ih ((taken origin adv).paid law paid).1 ((descend origin paid.rows ok).2 k v adv) tail


#print axioms maximal
#print axioms extendsToEnd
#print axioms allPrefixes
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree
