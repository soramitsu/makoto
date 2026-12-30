import HostWorkerJointReturn

/-! Tie the search at any prefix to the decoded handoff, the same
    installed driver and exact entry. A bound concerns continuing
    choices. Returning to the host is a separate terminal step. -/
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

def Complete (p : Schema.Program) (b d : Raw.Budget) (m : Mutex.Machine)
    (s : Joint) (n : Nat) :=
  ∀ ks t, play p b d m s ks = some t →
    Trace p b d m s ks t ∧ ks.length < n ∧ Ready p b d m t ∧
      (Stuck p b d m t → Ends p d m t) ∧
      ∃ more u, play p b d m t more = some u ∧ Stuck p b d m u ∧ Ends p d m u

theorem complete (origin : Origins p b m) (law : ListenerRules p b m)
    (paid : Paid p b s.pool xs) (ok : finish p b d m n s = true) :
    Complete p b d m s n := by
  intro plan v run
  obtain ⟨short,ready⟩ := covered origin law paid ok run
  exact ⟨played origin run,short,ready,maximal ready,allPrefixes origin law paid ok run⟩

theorem onBytes (hit : Signal.check bs a minimum slice b d ks = some (p,w,s))
    (ok : finish p b d (Configured.activeAt p a minimum slice b) n s = true) :
    let base := Configured.activeAt p a minimum slice b
    Raw.decodeAll bs = some p ∧ a.fid = 10 ∧
      Constructor.Entry.Dispatch.start p a = .handoff w ∧
      Trace p b d base (fresh w) ks s ∧ Complete p b d base s n := by
  obtain ⟨dec,id,start,trace⟩ := fromCore hit
  have law := Signal.rules hit
  exact ⟨dec,id,start,trace,complete boundOrigin law (trace.paid law (initial p b w)).1 ok⟩

theorem whole (hit : Signal.check bs a minimum slice b d [] = some (p,w,s))
    (ok : finish p b d (Configured.activeAt p a minimum slice b) n s = true) :
    Raw.decodeAll bs = some p ∧ Constructor.Entry.Dispatch.start p a = .handoff w ∧
    Complete p b d (Configured.activeAt p a minimum slice b) (fresh w) n := by
  obtain ⟨dec,_,start,trace,done⟩ := onBytes hit ok
  cases trace
  exact ⟨dec,start,done⟩


#print axioms complete
#print axioms onBytes
#print axioms whole
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree
