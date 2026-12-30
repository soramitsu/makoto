import HostWorkerJointAwakened

/-! Every maximal suffix of a closed tree delivers an outstanding
    no-deadline wait. The same prefix may also extend to other
    schedules, all of which must respect the depth certificate. -/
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

def Delivered (p : Schema.Program) (b d : Raw.Budget) (m : Mutex.Machine)
    (s : Joint) (ks : List Choice) (t : Joint) :=
  ∃ front i rest u v, ks = front ++ .signal i :: rest ∧ front.all quiet = true ∧
    Trace p b d m s front u ∧ u.main = s.main ∧
    step p b d m u (.signal i) = some v ∧ Signalled p b m u i v ∧
    v.main.wait = .ready ∧ v.main.wake = some Positive.codes.ok ∧
    Consumed p b d m v rest t

theorem delivered (path : Trace p b d m s ks t)
    (wait : s.main.wait = .park none) (openAt : s.main.result = none)
    (closed : Cooperative.Active t.main ∨ (ks.map slot).count 1 ≠ 0) :
    Delivered p b d m s ks t := by
  obtain ⟨front,i,rest,u,v,eq,silent,seen,prior,hit,notice,ready,wake,tail⟩ :=
    postedFirst path wait openAt closed
  have remaining : Cooperative.Active t.main ∨ (rest.map slot).count 1 ≠ 0 := by
    have priorTurns := seen.dormant wait silent
    simpa [eq, List.count_append, priorTurns,slot,notice.worker] using closed
  exact ⟨front,i,rest,u,v,eq,silent,seen,prior,hit,notice,ready,wake,
    retried tail ready wake remaining⟩

theorem concatenate {more : List Choice} (path : Trace p b d m s ks t)
    (rest : Trace p b d m t more u) : Trace p b d m s (ks ++ more) u := by
  induction path with
  | done => exact rest
  | move used ev _ ih => exact .move used ev (ih rest)

theorem allDeliveries
    (exec : Execution bs p a q b d (activeAt p a minimum slice b) n)
    (path : Trace p b d (activeAt p a minimum slice b) (fresh q) ks s)
    (wait : s.main.wait = .park none) (openAt : s.main.result = none) :
    let driver := activeAt p a minimum slice b
    (∃ more t, Trace p b d driver s more t ∧ Stuck p b d driver t) ∧
    ∀ more t, Trace p b d driver s more t → Stuck p b d driver t →
      ks.length + more.length < n ∧ Ends p d driver t ∧ Delivered p b d driver s more t := by
  obtain ⟨_,_,_,_,more,t,run,last,_⟩ := exec.schedules ks s path.replay
  refine ⟨⟨more,t,played boundOrigin run,last⟩,?_⟩
  intro extra v suffix stop
  obtain ⟨_,bound,_,final,_⟩ := exec.schedules _ _ (concatenate path suffix).replay
  have closed := final stop
  rw [List.length_append] at bound
  exact ⟨bound,closed,delivered suffix wait openAt (.inl closed.1)⟩

#print axioms delivered
#print axioms concatenate
#print axioms allDeliveries
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Finite
