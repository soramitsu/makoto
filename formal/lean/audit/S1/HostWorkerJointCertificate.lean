import HostWorkerJointParent

/-! For any selected schedule, interpret an ordinary task fault in
    the same joint state. Worker notification requires the checked
    posting and retirement. Other workers cannot mask a failure. -/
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

def Explained (p : Schema.Program) (b d : Raw.Budget) (m : Mutex.Machine) (s : Joint) :=
  ∀ i tag w why, s.pool.tasks.read i = some (.live tag w) →
    Tasks.Fire m s.pool i tag (m.dispatch w) (.fault why) →
      (i = 1 ∧ Pending p d s) ∨
      (i ≠ 1 ∧ why = .invalid ∧ ∃ t, notify p b m s i = some t ∧ Signalled p b m s i t)

theorem reasons (origin : Origins p b m) (ready : Ready p b d m s) :
    Explained p b d m s := by
  intro i tag w why live fire
  by_cases parent : i = 1
  · subst i
    exact .inl ⟨rfl,parentFault origin ready live fire⟩
  exact .inr ⟨parent,workerFault origin ready parent live fire⟩

theorem checkedEntry (hit : Signal.check bs a minimum slice b d [] = some (p,w,s))
    (ok : finish p b d (Configured.activeAt p a minimum slice b) n s = true) :
    let driver := Configured.activeAt p a minimum slice b
    Raw.decodeAll bs = some p ∧ a.fid = 10 ∧
      Constructor.Entry.Dispatch.start p a = .handoff w ∧
      Complete p b d driver (fresh w) n ∧
      ∀ ks t, Trace p b d driver (fresh w) ks t →
        Explained p b d driver t ∧ (Stuck p b d driver t → Ends p d driver t) := by
  obtain ⟨dec,start,good⟩ := whole hit ok
  refine ⟨dec,(fromCore hit).2.1,start,good,?_⟩
  intro ks t trace
  obtain ⟨_,_,ready,last,_⟩ := good ks t trace.replay
  exact ⟨reasons boundOrigin ready,last⟩


#print axioms reasons
#print axioms checkedEntry
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree
