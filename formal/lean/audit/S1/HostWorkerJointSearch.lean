import HostWorkerJointLive

/-! A successful closed check has no depth cutoff left to discharge.
    Even when the parent can return, every other enabled transition
    must pass. A table with only blocked tasks cannot close. -/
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

def finish (p : Schema.Program) (b d : Raw.Budget) (m : Mutex.Machine) :
    Nat → Joint → Bool
  | 0,_ => false
  | n+1,s =>
    let next := moves p b d m s
    allLive p b d m s && (zero p d m s || !next.isEmpty) && next.all (finish p b d m n)

def Ready (p : Schema.Program) (b d : Raw.Budget) (m : Mutex.Machine) (s : Joint) :=
  Responds p b d m s ∧ (zero p d m s = true ∨ ∃ k t, step p b d m s k = some t)

theorem descend (origin : Origins p b m) (rows : Roster s.pool)
    (ok : finish p b d m (n+1) s = true) :
    Ready p b d m s ∧ ∀ k t, step p b d m s k = some t → finish p b d m n t = true := by
  simp only [finish,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true] at ok
  obtain ⟨⟨live,next⟩,children⟩ := ok
  refine ⟨⟨(live_iff rows).mp live,?_⟩,fun _ _ hit => children _ (enumerated origin rows hit)⟩
  rcases next with endAt|more
  · exact .inl endAt
  cases h : moves p b d m s with
  | nil => simp [h] at more
  | cons t ts =>
    obtain ⟨k,run,_⟩ := picked origin (show t ∈ moves p b d m s by simp [h])
    exact .inr ⟨k,t,run⟩

theorem covered (origin : Origins p b m) (law : ListenerRules p b m)
    (paid : Paid p b s.pool xs) (ok : finish p b d m n s = true)
    (run : play p b d m s ks = some t) :
    ks.length < n ∧ Ready p b d m t := by
  induction ks generalizing s xs n with
  | nil =>
    cases n with
    | zero => contradiction
    | succ n =>
      cases run
      exact ⟨Nat.zero_lt_succ _,(descend origin paid.rows ok).1⟩
  | cons k ks ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨u,first,rest⟩ := Option.bind_eq_some_iff.mp run
      have pass := (descend origin paid.rows ok).2 k u first
      obtain ⟨short,done⟩ := ih ((taken origin first).paid law paid).1 pass rest
      exact ⟨Nat.succ_lt_succ short,done⟩


#print axioms descend
#print axioms covered
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree
