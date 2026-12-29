import FrameVectorReadExact
import FrameVectorReadEvents

/-! Replay a diagnostic trace against the checked frame driver.
    The next input is consumed only at an active state. A return
    accepts only at the end of input, with the measured counter
    and Boolean. The driver never takes its next state from input. -/

namespace NativeProof.Frames.Vector.Readback
open RuntimeFrame RuntimeEntry RuntimeTrace TypeErasure
open Storage.Memory Storage.Memory.Events
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def accepts (row : List Nat) (ticks : Nat) (h : Heap) (frames : List Frame) : Bool :=
  match decode row with
  | none => false
  | some v => encode v == Trace.snapshot ticks h frames

def replay (a : Allocator) (p : Program) : Nat → World → Trace.Rows → Option (Nat × Bool)
  | _, ⟨_,.returned ticks (.flag answer) _⟩, [] => some (ticks,answer)
  | fuel+1, x@⟨h,.active n frames⟩, row::rows => do
    if accepts row n h frames then
      let y ← Vector.next a p x
      replay a p fuel y rows
    else none
  | _, _, _ => none

variable {p : Program} {a : Allocator} {fs : Signatures} {x : World} {ticks fuel n : Nat}
    {answer : Bool} {rows : Trace.Rows} {h : Heap} {frames : List Frame} {row : List Nat}

theorem accepted (ok : accepts row n h frames = true) :
    row = Trace.snapshot n h frames := by
  unfold accepts at ok
  split at ok
  · contradiction
  · rename_i read
    exact (canonical read).1.trans (eq_of_beq ok)

theorem acceptsRow (safe : Raw.Events.ReadyAt fs ⟨h,.active n frames⟩)
    (source : Origin.StackOK h frames) :
    accepts (Trace.snapshot n h frames) n h frames = true := by
  have ok := stack (ticks := n) (typed safe) source
  rw [accepts,ok]
  exact beq_iff_eq.mpr (canonical ok).1.symm

theorem collected (ok : replay a p fuel x rows = some (ticks,answer)) (seen : Trace.Rows) :
    Trace.collect a p fuel x seen = some (seen.reverse ++ rows,ticks,answer) := by
  induction fuel generalizing x rows seen with
  | zero =>
    rcases x with ⟨_,st⟩
    cases st with
    | active => cases ok
    | returned _ v =>
      cases v <;> cases rows <;> cases ok
      simp [Trace.collect]
  | succ fuel ih =>
    rcases x with ⟨h,st⟩
    cases st with
    | returned _ v =>
      cases v <;> cases rows <;> cases ok
      simp [Trace.collect]
    | active n frames =>
      cases rows with
      | nil => cases ok
      | cons row rows =>
        rw [replay] at ok
        split at ok
        · rename_i test
          obtain ⟨y,go,later⟩ := Option.bind_eq_some_iff.mp ok
          rw [Trace.collect,go]
          simpa [accepted test] using ih later (row :: seen)
        · contradiction

theorem recover (checked : Raw.Checked p fs) (safe : Raw.Events.ReadyAt fs x)
    (source : Origin.Ready x) (ok : Vector.run a p fuel x = some (ticks,answer)) :
    ∃ rows, replay a p fuel x rows = some (ticks,answer) := by
  induction fuel generalizing x with
  | zero =>
    rcases x with ⟨_,st⟩
    cases st with
    | active => cases ok
    | returned _ v =>
      cases v <;> cases ok
      exact ⟨[],rfl⟩
  | succ fuel ih =>
    rcases x with ⟨h,st⟩
    cases st with
    | returned _ v =>
      cases v <;> cases ok
      exact ⟨[],rfl⟩
    | active n frames =>
      obtain ⟨y,go,later⟩ := Option.bind_eq_some_iff.mp ok
      have edge := advanced go
      have safe' := Raw.Events.after checked safe ((Raw.Events.pass safe).mp edge)
      obtain ⟨rows,ok⟩ := ih safe' (Origin.step source edge) later
      exact ⟨Trace.snapshot n h frames :: rows,by simp [replay,acceptsRow safe source,go,ok]⟩

theorem faithful (checked : Raw.Checked p fs) (safe : Raw.Events.ReadyAt fs x)
    (source : Origin.Ready x) :
    replay a p fuel x rows = some (ticks,answer) ↔
      Trace.collect a p fuel x [] = some (rows,ticks,answer) := by
  constructor
  · exact fun ok => collected ok []
  · intro run
    obtain ⟨seen,ok⟩ := recover checked safe source (Trace.matched run).1
    have same : seen = rows := congrArg Prod.fst (Option.some.inj ((collected ok []).symm.trans run))
    exact same ▸ ok

theorem unique {other : Trace.Rows} {k : Nat} {b : Bool}
    (ok : replay a p fuel x rows = some (ticks,answer))
    (another : replay a p fuel x other = some (k,b)) :
    rows = other ∧ ticks = k ∧ answer = b := by
  have same := Option.some.inj ((collected ok []).symm.trans (collected another []))
  simpa using same

def invoke (p : Program) (f : TypedFn) (c w : List Nat) (n : Nat) (rows : Trace.Rows) :
    Option (Nat × Bool) :=
  replay available p Cursor.budget (initial Vector.base f (params c w n)) rows

variable {f : TypedFn} {c w : List Nat} {host : RuntimeRefinement.Calls}

theorem verdict (checked : Raw.Checked p fs) (valid : f.valid fs = true)
    (sig : f.signature.params = Admission.signature) (width : Raw.Events.Words c w n) :
    (∃ rows, invoke p f c w n rows = some (ticks,answer)) ↔
      Raw.verdict p Cursor.budget (Storage.start f (params c w n)) = some (ticks,answer) := by
  rw [← Vector.compare checked valid sig width]
  constructor
  · rintro ⟨rows,ok⟩
    have log := collected ok []
    exact (Trace.matched log).1
  · intro done
    apply recover checked _ (Origin.entry _ _ _) done
    rw [Raw.Events.ReadyAt,entry]
    exact Raw.Events.ready valid sig width

def recorded (p : Program) (f : TypedFn) (host : RuntimeRefinement.Calls) : Prop :=
  ∀ c w n, Admission.Generated c w n → host c w n (.ok (.returned (.bool true))) →
    ∃ rows ticks, invoke p f c w n rows = some (ticks,true)

theorem criterion (checked : Raw.Checked p fs) (valid : f.valid fs = true)
    (sig : f.signature.params = Admission.signature) :
    recorded p f host ↔ Raw.covered p f host := by
  rw [Raw.bounded checked valid sig]
  constructor
  · intro observations c w n made called
    obtain ⟨rows,ticks,ran⟩ := observations c w n made called
    exact ⟨ticks,(verdict checked valid sig (Raw.Events.words made)).mp ⟨rows,ran⟩⟩
  · intro coverage c w n made called
    obtain ⟨ticks,done⟩ := coverage c w n made called
    obtain ⟨rows,ran⟩ := (verdict checked valid sig (Raw.Events.words made)).mpr done
    exact ⟨rows,ticks,ran⟩

run_cmd do
  checkNativeProofAxioms ``collected
  checkNativeProofAxioms ``recover
  checkNativeProofAxioms ``faithful
  checkNativeProofAxioms ``unique
  checkNativeProofAxioms ``verdict
  checkNativeProofAxioms ``criterion

end NativeProof.Frames.Vector.Readback
