import HostWorkerJointEarliest

/-! A parked listener cannot reach a return by ordinary interleaving.
    Recover the first real posting, the worker retirement and the
    exact continuation, without assuming fairness or a time limit. -/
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

def Notified (p : Schema.Program) (b d : Raw.Budget) (m : Mutex.Machine)
    (s : Joint) (ks : List Choice) (t : Joint) :=
  ∃ front i rest u v, ks = front ++ .signal i :: rest ∧ front.all quiet = true ∧
    Trace p b d m s front u ∧ u.main = s.main ∧
    step p b d m u (.signal i) = some v ∧ Signalled p b m u i v ∧
    v.main.wait = .ready ∧ v.main.wake = some Positive.codes.ok ∧
    Trace p b d m v rest t

theorem postedFirst (path : Trace p b d m s ks t)
    (wait : s.main.wait = .park none) (openAt : s.main.result = none)
    (closed : Cooperative.Active t.main ∨ (ks.map slot).count 1 ≠ 0) :
    Notified p b d m s ks t := by
  induction path with
  | done =>
    rcases closed with closed | none
    · rw [closed.1] at wait; contradiction
    · exact (none rfl).elim
  | @move s v t k ks used event tail ih =>
    rcases stopped wait used with ⟨i,grant,rfl,notParent⟩ | ⟨i,rfl⟩
    · have same : v.main = s.main := by cases event; assumption
      obtain ⟨front,j,rest,u,z,eq,silent,seen,held,hit,notice,ready,sent,suffix⟩ :=
        ih (same ▸ wait) (same ▸ openAt) (by simpa [slot,notParent] using closed)
      exact ⟨.select i grant :: front,j,rest,u,z,by rw [eq];rfl,by simp [quiet,silent],
        .move used event seen,held.trans same,hit,notice,ready,sent,suffix⟩
    · cases event with
      | signal notice =>
        refine ⟨[],i,ks,s,v,rfl,rfl,.done,rfl,used,notice,?_,?_,tail⟩ <;>
          simp [notice.wake,Cooperative.unpark,openAt,wait,Cooperative.Meta.woken]

#print axioms postedFirst
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Finite
