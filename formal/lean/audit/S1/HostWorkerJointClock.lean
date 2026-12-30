import HostMixedSoloRefusal

/-! No-deadline parking has the same effect at every wall time.
    For ordinary turns a second grant is needed only for a spawn. -/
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

theorem timeless (p : Schema.Program) (d : Raw.Budget) (s : Joint) (now : Nat) :
    Signal.sleep p d s now = Signal.sleep p d s 0 := by
  simp [Signal.sleep,Positive.sleep,Cooperative.park]

theorem granted {tag : Nat} {yes : Bool} (live : s.pool.tasks.read i = some (.live tag w))
    (run : turn p b m s i yes = some t) :
    ∃ grant ∈ Segments.grants (m.dispatch w), turn p b m s i grant = some t := by
  simp only [turn,live] at run ⊢
  unfold Signal.select at run ⊢
  generalize m.dispatch w = act at run ⊢
  cases act <;> cases yes <;> first
    | exact ⟨false,by simp [Segments.grants],run⟩
    | exact ⟨true,by simp [Segments.grants],run⟩


#print axioms timeless
#print axioms granted
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree
