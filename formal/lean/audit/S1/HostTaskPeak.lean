import HostTaskLevelCuts

/-! Charge all frames of a task at their highest procedure tier.
    A return can restore a caller of higher tier than the callee.
    Its contribution was already present in the suspended frames. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Raw
variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {xs : List Stmt} {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}
variable {s z : Raw.Config Window} {a : Advice} {v : Raw.Frame Window}
    {k out : Spine Window} {c : Cont Window} {root : Raw.Block} {l : Raw.Loop}
variable {h : Nat → Nat} {op : Raw.Op} {q u child : Node obs}

def suspended (h : Nat → Nat) : List (Raw.Frame Window) → Nat
  | [] => 0
  | f :: fs => max (h f.fid) (suspended h fs)

def peak (h : Nat → Nat) (s : Raw.Config Window) :=
  max (h s.live.fid) (suspended h s.saved)

theorem Invokes.peak (along : ∀ {i j}, Chain p i j → h j ≤ h i) (invokes : Invokes p s.live.fid op) :
    Levels.peak h (Raw.act Raw.machine b s op).state ≤ Levels.peak h s := by
  cases op <;> simp only [Raw.act]
  case ret =>
    split
    · exact Nat.le_refl _
    next u more eq =>
      simp only [Levels.peak,eq,suspended]
      exact Nat.le_max_right _ _
  case jump => split <;> exact Nat.le_refl _
  case call =>
    split
    · exact Nat.le_refl _
    simp only [Levels.peak,Raw.start,suspended]
    exact Nat.max_le.mpr ⟨Nat.le_trans (along invokes) (Nat.le_max_left _ _),Nat.le_refl _⟩
  all_goals exact Nat.le_refl _

theorem Sourced.ceiling (along : ∀ {i j}, Chain p i j → h j ≤ h i) (src : Sourced p s) :
    Levels.peak h (Raw.step Raw.machine p b a s).state ≤ Levels.peak h s := by
  unfold Raw.step
  cases stack : s.live.stack with
  | nil => exact Nat.le_refl _
  | cons cont k =>
    cases cont with
    | loop l phase fresh =>
      cases phase <;> simp only [Raw.dispatch,Raw.phaseStep]
      all_goals repeat' first | exact Nat.le_refl _ | split
    | block w =>
      cases read : Raw.machine.fetch w with
      | none => simp only [Raw.dispatch,read,Raw.fetch]; exact Nat.le_refl _
      | some pair =>
        obtain ⟨st,next⟩ := pair
        simp only [Raw.dispatch,read,Raw.fetch]
        split
        · exact Nat.le_refl _
        split
        · exact Nat.le_refl _
        exact Invokes.peak along (src.invokes stack read)

theorem Sourced.peak (ok : Suitable p h) (src : Sourced p s) :
    Levels.peak h (Raw.step Raw.machine p b a s).state ≤ Levels.peak h s :=
  src.ceiling ok.along

#print axioms Sourced.peak
#print axioms Invokes.peak
#print axioms Sourced.ceiling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
