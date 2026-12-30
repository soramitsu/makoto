import HostCellContinuousStep

/-! Returning early from a callback changes the worker clock alone.
    An earlier cursor can take the same productive control step. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Early
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {c t : Config}
    {f : Func} {m u : Mem} {n i d k : Nat} {w : Start}

abbrev E := Raw.Event Raw.Window

def prior (d : Nat) (c : Config) : Config := {c with ticks := c.ticks - d}

def Fits (d : Nat) (later earlier : E) : Prop :=
  later.status = .running ∨ later.status = .returned →
    earlier.status = later.status ∧ earlier.state = prior d later.state ∧ d ≤ later.state.ticks

theorem act (paid : d ≤ c.ticks) (op : Raw.Op) :
    Fits d (Raw.act Raw.machine b c op) (Raw.act Raw.machine b (prior d c) op) := by
  cases op <;> simp only [Raw.act,prior] <;> try exact fun _ => ⟨rfl,rfl,paid⟩
  all_goals split <;> exact fun _ => ⟨rfl,rfl,paid⟩

theorem step (paid : d ≤ c.ticks) (a : Raw.Advice) :
    Fits d (Raw.step Raw.machine p b a c) (Raw.step Raw.machine p b a (prior d c)) := by
  have charge : c.ticks - d + 1 = c.ticks + 1 - d := by omega
  have later : d ≤ c.ticks + 1 := by omega
  simp only [Raw.step,prior]
  cases h : c.live.stack with
  | nil => exact fun _ => ⟨rfl,rfl,paid⟩
  | cons next tail =>
    cases next with
    | block block =>
      simp only [Raw.dispatch]
      cases found : Raw.machine.fetch block with
      | none => exact fun _ => ⟨rfl,rfl,paid⟩
      | some args =>
        obtain ⟨stmt,next⟩ := args
        simp only [Raw.fetch,charge]
        split
        · exact fun _ => ⟨rfl,rfl,paid⟩
        by_cases short : c.ticks+1 > b.steps
        · simp [short,Fits,Raw.stop]
        rw [if_neg short,if_neg (show ¬c.ticks+1-d > b.steps by omega)]
        exact act (c := {c with live := {c.live with stack := .block next :: tail, waited := false}, ticks := c.ticks+1}) later _
    | loop l phase first =>
      cases phase with
      | top =>
        simp only [Raw.dispatch,Raw.phaseStep,charge]
        by_cases short : c.ticks+1 > b.steps
        · simp [short,Fits,Raw.stop]
        rw [if_neg short,if_neg (show ¬c.ticks+1-d > b.steps by omega)]
        exact fun _ => ⟨rfl,rfl,later⟩
      | head =>
        simp only [Raw.dispatch,Raw.phaseStep]
        split <;> try exact fun _ => ⟨rfl,rfl,paid⟩
        split <;> exact fun _ => ⟨rfl,rfl,paid⟩
      | body => exact fun _ => ⟨rfl,rfl,paid⟩

#print axioms act
#print axioms step

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Early
