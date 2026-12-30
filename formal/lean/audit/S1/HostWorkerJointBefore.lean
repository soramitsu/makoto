import HostWorkerJointCriterion

/-! A prefix check for services that may diverge. At depth zero it
    inspects no states. At depth one it requires progress at the
    current state, including workers waiting for a wakeup. -/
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

def inspect (p : Schema.Program) (b d : Raw.Budget) (m : Mutex.Machine) (s : Joint) : Bool :=
  allLive p b d m s && (zero p d m s || !(moves p b d m s).isEmpty)

theorem inspected (origin : Origins p b m) (rows : Roster s.pool) :
    inspect p b d m s = true ↔ Ready p b d m s := by
  simp only [inspect,Bool.and_eq_true,Bool.or_eq_true,live_iff rows,Ready]
  apply and_congr_right
  intro _
  apply or_congr_right
  constructor
  · intro yes
    cases h : moves p b d m s with
    | nil => simp [h] at yes
    | cons t ts =>
      obtain ⟨k,hit,_⟩ := picked origin (show t ∈ moves p b d m s by simp [h])
      exact ⟨k,t,hit⟩
  · rintro ⟨k,t,hit⟩
    have mem := enumerated origin rows hit
    cases h : moves p b d m s with
    | nil => simp [h] at mem
    | cons => simp

def before (p : Schema.Program) (b d : Raw.Budget) (m : Mutex.Machine) :
    Nat → Joint → Bool
  | 0,_ => true
  | n+1,s => inspect p b d m s && (moves p b d m s).all (before p b d m n)

theorem exactPrefix (origin : Origins p b m) (law : ListenerRules p b m)
    (paid : Paid p b s.pool xs) :
    before p b d m n s = true ↔
      ∀ ks t, Trace p b d m s ks t → ks.length < n → Ready p b d m t := by
  induction n generalizing s xs with
  | zero => simp [before]
  | succ n ih =>
    rw [before,Bool.and_eq_true,inspected origin paid.rows,List.all_eq_true]
    constructor
    · rintro ⟨here,children⟩ ks t path bound
      cases path with
      | done => exact here
      | move used first tail =>
        exact (ih (first.paid law paid).1).mp (children _ (enumerated origin paid.rows used))
          _ _ tail (Nat.lt_of_succ_lt_succ bound)
    · intro all
      refine ⟨all [] s .done (Nat.zero_lt_succ _),?_⟩
      intro t mem
      obtain ⟨k,hit,ev⟩ := picked origin mem
      apply (ih (ev.paid law paid).1).mpr
      intro ks u path len
      exact all (k::ks) u (.move hit ev path) (Nat.succ_lt_succ len)

#print axioms inspected
#print axioms exactPrefix
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Finite
