import HostLeafBound
import HostLeafRun

/-! Reserve a deadline for the resumed caller. The current activation
    has a finite height below that deadline, so the same reservation is
    available again after a control step which costs no tick. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {g f : Func} {c : Raw.Config Window} {m : Calls.State}
  {obs : Machine.Obs} {w : Effects.World} {b : Raw.Budget} {root : Origin}
  {slots : List Nat} {I : Continue Window} {Q : Machine.Goal Window} {high : Nat}

private theorem stepTicks (p : Schema.Program) (b : Raw.Budget) (a : Advice)
    (c : Raw.Config Window) :
    (Raw.step machine p b a c).state.ticks ≤ c.ticks+1 := by
  simp only [Raw.step]
  cases top : c.live.stack with
  | nil => exact Nat.le_succ _
  | cons e k =>
    cases e with
    | loop l phase =>
      cases phase <;> simp only [Raw.dispatch,Raw.phaseStep] <;>
        (repeat' split) <;> first | exact Nat.le_succ _ | exact Nat.le_refl _
    | block x =>
      simp only [Raw.dispatch]
      cases machine.fetch x with
      | none => exact Nat.le_succ _
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        simp only [Raw.fetch]
        split
        · exact Nat.le_succ _
        · split
          · exact Nat.le_refl _
          · exact Nat.le_of_eq (Raw.actionCost _ _ _ _).2

def due (I : Continue Window) (limit : Nat) : Continue Window :=
  fun c m w => c.ticks ≤ limit → I c m w

variable [Meaning]

def TimedChild (p : Schema.Program) (I : Continue Window) (high : Nat) (c : Raw.Config Window)
    (m : Calls.State) (w : Effects.World) : Prop :=
  ∃ limit n g, limit ≤ high ∧ c.ticks + n ≤ limit ∧ p.fns[m.live.fid]? = some g ∧
    Bound p g c.live.stack m.live.store n ∧ Child p (due I limit) c m w

def timedExtend (p : Schema.Program) (I : Continue Window) (high : Nat) : Continue Window :=
  fun c m w => I c m w ∨ TimedChild p I high c m w

theorem TimedChild.time (child : TimedChild p I high c m w) : c.ticks < high := by
  obtain ⟨_,_,_,_,_,_,bound,_⟩ := child
  have := bound.pos
  omega

theorem timedChildStep (selected : selection p slots = true) (inv : Inv slots.contains root p b c m)
    (child : TimedChild p I high c m w) (fresh : spent machine b c = false) (rs : Machine.Tape obs) :
    localGoal p b Q (timedExtend p I high) c
      (effectAt machine (Machine.engine obs) p f ⟨m,w,rs⟩ c.live.stack) := by
  obtain ⟨limit,n,g,high',time,fn,bound,ordinary⟩ := child
  have holds := childStep (Q := Q) (f := f) selected inv ordinary fresh rs
  have progress := advance (f := f) (closedCalls selected) inv fresh w rs
  obtain ⟨h,_,_,_,idx,_,_,saved,_,leaf,_⟩ := ordinary
  rw [fn] at idx
  cases idx
  cases leaf with
  | move quiet _ keep _ _ =>
    have plain : Machine.Plain machine p c.live.stack := by
      cases top : c.live.stack with
      | nil => trivial
      | cons e k =>
        cases e with
        | loop => trivial
        | block x =>
          intro stmt next found
          have no := quiet x k stmt next top found
          cases kind : stmt.kind <;> try rfl
          exact absurd kind (no _ _ _ _)
    rw [Machine.unchanged _ plain] at holds progress ⊢
    cases eff : effectAt machine Calls.engine p f m c.live.stack with
    | error e => rw [eff] at holds; exact holds
    | ok d =>
      rw [eff] at holds progress
      have shape : Calls.shape p d.data = true := progress.1
      simp only [Machine.ordinary,localGoal] at holds ⊢
      cases result : d.result <;> rw [result] at holds
      case some => exact holds
      have elapsed := stepTicks p b d.advice c
      have positive := bound.pos
      rcases holds with resume | further
      · exact .inl (resume (by omega))
      right
      rcases Goal.sameStep quiet fn eff with
        ⟨e,ran,rfl,none⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,answer,_⟩
      · have typed := Goal.actTyped (S := (Calls.lifted m e).data) shape fn
        cases n with
        | zero => contradiction
        | succ n =>
          rw [Bound] at bound
          exact ⟨limit,n,g,high',by omega,fn,
            bound e ran none typed c b rfl fresh (keep e ran none typed b fresh),further⟩
      · obtain ⟨_,_,_,_,_,_,_,later,_⟩ := further
        rcases (Calls.answerStack answer).2 with ⟨empty,_⟩ | ⟨_,_,_,_,tags⟩
        · rw [saved] at empty; contradiction
        · have := congrArg List.length tags
          simp [Calls.tagsLength,saved,later] at this

end Makoto.S1.HostLive.StaticFlow.Sequence
