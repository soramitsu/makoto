import HostFlowCeiling
import HostConditionPackage

/-! The remaining contract obligations after checking a selection.
    These conditions see a single instruction at a time. They do not ask
    for successful execution, shape checks, a complete trace or a bound
    on driver fuel. A clock bound is needed only for total correctness. -/
namespace Makoto.S1.HostLive.StaticFlow
open Schema Raw Full Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {root : Origin}
  {slots : List Nat} {c z : Raw.Config Window} {m : Calls.State}
  {obs : Machine.Obs} {w : Effects.World} {n bound : Nat} {limit : Bool}
  {Q : Machine.Goal Window} {I : Continue Window}

/-- Only a named language fault, a continuation fact, or the final
    value and world remain to be checked at an instruction. -/
def localGoal (p : Schema.Program) (b : Raw.Budget) (Q : Machine.Goal Window)
    (I : Continue Window) (c : Raw.Config Window) : X (Machine.Change obs) → Prop
  | .error why => ¬ Static.Named why
  | .ok d =>
    let after := (Raw.step machine p b d.advice c).state
    match d.result with
    | none => I after d.data.calls d.data.world
    | some v => Q after d.data.calls d.data.world v

/-- A source invariant cannot inspect the reply tape. Each transition
    has to work for every choice of the current reply. -/
structure Duties (slots : List Nat) (root : Origin) (p : Schema.Program) (f : Func)
    (obs : Machine.Obs) (b : Raw.Budget) (limit : Bool) (bound : Nat)
    (Q : Machine.Goal Window) (I : Continue Window) : Prop where
  time : limit = false → ∀ c m w, Inv slots.contains root p b c m → I c m w → c.ticks < bound
  step : ∀ c m w, Inv slots.contains root p b c m → I c m w → Full.spent machine b c = false →
    ∀ rs : Machine.Tape obs, localGoal p b Q I c
      (Full.effectAt machine (Machine.engine obs) p f ⟨m,w,rs⟩ c.live.stack)

def roomFor (p : Schema.Program) (b : Raw.Budget) (bound n : Nat) (c : Raw.Config Window) :=
  Ceiling.valid machine p b.depth c ∧ bound ≤ b.steps ∧ 10 * (bound - c.ticks) + Raw.charge c < n

private theorem timeLeft (low : c.ticks < b.steps) : Full.spent machine b c = false := by
  unfold Full.spent
  split <;> simp [Nat.not_le.mpr low]

private theorem lessFuel {a : Advice} (room : roomFor p b bound (n+1) c)
    (go : (Raw.step machine p b a c).status = .running)
    (next : (Raw.step machine p b a c).state.ticks < bound) :
    roomFor p b bound n (Raw.step machine p b a c).state := by
  have smaller := Raw.decreases machine p b a c (by rw [go]; rfl)
  refine ⟨(Ceiling.stepOK (b := b) room.1 a).2,room.2.1,?_⟩
  obtain ⟨_,time,cost⟩ := room
  simp only [Raw.rank] at smaller
  omega

theorem discharge (checked : selection p slots = true)
    (duties : Duties slots root p f obs b limit bound Q I)
    (inv : Inv slots.contains root p b c m) (here : I c m w)
    (room : limit = false → roomFor p b bound n c) :
    generate machine p f obs b limit Q n c m w := by
  apply equivalent.mpr
  intro rs
  induction n generalizing c m w rs with
  | zero =>
    have allowed : limit = true := by
      cases h : limit
      · exact (Nat.not_lt_zero _ (room h).2.2).elim
      · rfl
    exact ⟨rfl,allowed⟩
  | succ n ih =>
    rw [Full.drive]
    cases used : Full.spent machine b c with
    | true =>
      have allowed : limit = true := by
        cases h : limit
        · have free := timeLeft (Nat.lt_of_lt_of_le (duties.time h _ _ _ inv here) (room h).2.1)
          rw [used] at free
          contradiction
        · rfl
      exact ⟨rfl,allowed⟩
    | false =>
      have progress := advance (f := f) (closedCalls checked) inv used w rs
      have holds := duties.step _ _ _ inv here used rs
      cases ran : Full.effectAt machine (Machine.engine obs) p f ⟨m,w,rs⟩ c.live.stack with
      | error why =>
        rw [ran] at progress holds
        rcases progress with named | ⟨rfl,zero,call⟩
        · exact (holds named).elim
        have allowed : limit = true := by
          cases h : limit
          · have abort := depthAbort checked inv call used zero
            exact ((Ceiling.stepOK (b := b) (room h).1 {}).1 abort).elim
          · rfl
        exact ⟨rfl,allowed⟩
      | ok d =>
        rw [ran] at progress holds
        obtain ⟨shape,after⟩ := progress
        have typed : (Machine.engine obs).shape p f d.data = true := shape
        simp only [Bool.false_eq_true,if_false,typed,if_true]
        rcases after with ⟨go,none,next⟩ | ⟨back,v,ret,finish,_⟩
        · simp only [localGoal,none] at holds
          have rest := ih next holds (fun h => lessFuel (room h) go (duties.time h _ _ _ next holds))
            d.data.tape
          simp only [go,none]
          cases run : Full.drive machine (Machine.engine obs) p f b n
              (Raw.step machine p b d.advice c).state d.data <;> rw [run] at rest <;> exact rest
        · have finalOK : (Machine.engine obs).finish p f d.data v = true := finish
          simp only [localGoal,ret] at holds
          simp only [back,ret,finalOK,if_true,accept]
          exact holds

#print axioms discharge
end Makoto.S1.HostLive.StaticFlow
