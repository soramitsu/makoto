import HostWorkerJointNotice

/-! A pending permit survives worker selections and later notifications.
    No second park or normal parent turn can consume it. Extract the
    actual retry that clears the first permit on the way to an exit. -/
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

def Consumed (p : Schema.Program) (b d : Raw.Budget) (m : Mutex.Machine)
    (s : Joint) (ks : List Choice) (t : Joint) :=
  ∃ front rest u v q basis, ks = front ++ .wake :: rest ∧
    Trace p b d m s front u ∧ u.main.wake = some Positive.codes.ok ∧
    u.pool.tasks.read 1 = some (.live 10 q) ∧ Positive.Retried p d q Positive.codes.ok basis ∧
    step p b d m u .wake = some v ∧ v.main.wake = none ∧ Trace p b d m v rest t

theorem held (event : Event p b d m s choice t) (stepOk : step p b d m s choice = some t)
    (other : choice ≠ .wake) (awake : s.main.wait = .ready)
    (sent : s.main.wake = some Positive.codes.ok) :
    t.main.wait = .ready ∧ t.main.wake = some Positive.codes.ok ∧ slot choice ≠ 1 := by
  cases event with
  | select same _ free _ =>
    refine ⟨same ▸ awake,same ▸ sent,?_⟩
    intro parent
    rw [(free parent).1.2.1] at sent
    contradiction
  | signal notice =>
    rw [notice.wake,Cooperative.unpark]
    split <;> simp [awake,sent,slot,notice.worker]
  | park =>
    cases idx : s.pool.tasks.read 1 with
    | none => simp [step,sleep,idx] at stepOk
    | some slot =>
      cases slot with
      | done => simp [step,sleep,idx] at stepOk
      | live tag w =>
        by_cases eq : tag = 10
        · subst tag; simp [step,sleep,idx,Positive.sleep,sent,guard] at stepOk; contradiction
        · simp [step,sleep,idx,eq] at stepOk
  | wake => contradiction

theorem retried (path : Trace p b d m s ks t)
    (awake : s.main.wait = .ready) (sent : s.main.wake = some Positive.codes.ok)
    (closed : Cooperative.Active t.main ∨ (ks.map slot).count 1 ≠ 0) :
    Consumed p b d m s ks t := by
  induction path with
  | done =>
    rcases closed with closed | none
    · rw [closed.2.1] at sent; contradiction
    · exact (none rfl).elim
  | @move s v t k ks used event tail ih =>
    by_cases wake : k = .wake
    · subst k
      cases event with
      | wake live has ran =>
        cases Option.some.inj (has.symm.trans sent)
        exact ⟨[],ks,s,_,_,_,rfl,.done,sent,live,ran,used,rfl,tail⟩
    obtain ⟨ok,keep,notParent⟩ := held event used wake awake sent
    obtain ⟨front,rest,u,z,q,basis,eq,seen,prior,live,ran,hit,clear,suffix⟩ := ih ok keep (by simpa [notParent] using closed)
    exact ⟨k::front,rest,u,z,q,basis,by rw [eq];rfl,.move used event seen,
      prior,live,ran,hit,clear,suffix⟩

#print axioms held
#print axioms retried
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Finite
