import FrameFlatTrace

/-! Replay the rows of the interpreter against the model. A row is taken
    only at a state that still runs, and only if it is the row of that
    state. The model never takes its next state from a row. A log that ends
    early, goes on after the return or differs in one number is refused. -/

namespace NativeProof.Frames.Flat
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
open Storage.Memory (Heap Slot File)
open Vector (Allocator)
open RuntimeRefinement
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def accepts (host : List Nat) (line : List Nat) (n : Nat) (h : Heap)
    (frames : List (Point File)) : Bool :=
  match decode line with
  | none => false
  | some v => encode v == row host n h frames

def replay (a : Allocator) (host : List Nat) (p : Program) : Nat → Stored → Rows →
    Option (Nat × Bool)
  | _, ⟨h,.returned n x s⟩, [] => answer ⟨h,.returned n x s⟩
  | fuel+1, ⟨h,.active n frames⟩, line::rows => do
    guard (accepts host line n h frames)
    let w ← step (blocks a host) p ⟨h,.active n frames⟩
    replay a host p fuel w rows
  | _, _, _ => none

variable {p : Program} {a : Allocator} {host : List Nat} {fs : Signatures} {w : Stored}
    {fuel n ticks : Nat} {yes : Bool} {rows : Rows} {h : Heap} {frames : List (Point File)}
    {line : List Nat} {f : TypedFn} {c ws : List Nat} {b d id : Nat} {calls : Calls}

theorem accepted (ok : accepts host line n h frames = true) : line = row host n h frames := by
  unfold accepts at ok
  split at ok
  · contradiction
  · rename_i read
    exact (canonical read).1.trans (eq_of_beq ok)

theorem acceptsRow (ok : Ready fs p ⟨h,.active n frames⟩) :
    accepts host (row host n h frames) n h frames = true := by
  simp only [accepts,readBack ok]
  exact beq_iff_eq.mpr rfl

theorem collected (ok : replay a host p fuel w rows = some (ticks,yes)) (seen : Rows) :
    collect a host p fuel w seen = some (seen.reverse ++ rows,ticks,yes) := by
  induction fuel generalizing w rows seen with
  | zero =>
    rcases w with ⟨h,st⟩
    cases st with
    | active => cases rows <;> cases ok
    | returned n x s =>
      cases rows with
      | nil =>
        have out : answer ⟨h,.returned n x s⟩ = some (ticks,yes) := ok
        simp [collect,out]
      | cons => cases ok
  | succ fuel ih =>
    rcases w with ⟨h,st⟩
    cases st with
    | returned n x s =>
      cases rows with
      | nil =>
        have out : answer ⟨h,.returned n x s⟩ = some (ticks,yes) := ok
        simp [collect,out]
      | cons => cases ok
    | active n frames =>
      cases rows with
      | nil => cases ok
      | cons line rows =>
        simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
        obtain ⟨_,test,w,go,later⟩ := ok
        have yes_ : accepts host line n h frames = true := by
          cases eq : accepts host line n h frames with
          | true => rfl
          | false => simp [guard,eq] at test
        rw [collect,go]
        simpa [accepted yes_] using ih later (line :: seen)

theorem ranRows (a : Allocator) (host : List Nat) (p : Program) (fuel : Nat) (w : Stored) (seen : Rows) :
    (collect a host p fuel w seen).map Prod.snd = (run (blocks a host) p fuel w).bind answer := by
  induction fuel generalizing w seen with
  | zero =>
    rcases w with ⟨h,st⟩
    cases st with
    | active => rfl
    | returned n x s =>
      simp only [collect,run,Option.bind_some,Option.map_map]
      cases answer ⟨h,.returned n x s⟩ <;> rfl
  | succ fuel ih =>
    rcases w with ⟨h,st⟩
    cases st with
    | returned n x s =>
      simp only [collect,run,Option.bind_some,Option.map_map]
      cases answer ⟨h,.returned n x s⟩ <;> rfl
    | active n frames =>
      simp only [collect,run]
      cases step (blocks a host) p ⟨h,.active n frames⟩ with
      | none => rfl
      | some w => exact ih _ _

theorem recover (checked : Raw.Checked p fs) (ready : Ready fs p w)
    (ok : (run (blocks a host) p fuel w).bind answer = some (ticks,yes)) :
    ∃ rows, replay a host p fuel w rows = some (ticks,yes) := by
  induction fuel generalizing w with
  | zero =>
    rcases w with ⟨h,st⟩
    cases st with
    | active => cases ok
    | returned => exact ⟨[],ok⟩
  | succ fuel ih =>
    rcases w with ⟨h,st⟩
    cases st with
    | returned => exact ⟨[],ok⟩
    | active n frames =>
      simp only [run,Option.bind_eq_bind,Option.bind_assoc,Option.bind_eq_some_iff] at ok
      obtain ⟨w,go,later⟩ := ok
      obtain ⟨rows,done⟩ := ih (ready.step checked go) (Option.bind_eq_some_iff.mpr later)
      exact ⟨row host n h frames :: rows,by simp [replay,guard,acceptsRow ready,go,done]⟩

/-- Replay accepts exactly the rows that the model prints. -/
theorem faithful (checked : Raw.Checked p fs) (ready : Ready fs p w) :
    replay a host p fuel w rows = some (ticks,yes) ↔
      collect a host p fuel w [] = some (rows,ticks,yes) := by
  constructor
  · exact fun ok => collected ok []
  · intro done
    have verdict : (run (blocks a host) p fuel w).bind answer = some (ticks,yes) := by
      rw [← ranRows a host p fuel w [],done]
      rfl
    obtain ⟨seen,ok⟩ := recover checked ready verdict
    have same : seen = rows := congrArg Prod.fst (Option.some.inj ((collected ok []).symm.trans done))
    exact same ▸ ok

theorem onlyRows {other : Rows} {k : Nat} {z : Bool}
    (ok : replay a host p fuel w rows = some (ticks,yes))
    (another : replay a host p fuel w other = some (k,z)) :
    rows = other ∧ ticks = k ∧ yes = z := by
  have same := Option.some.inj ((collected ok []).symm.trans (collected another []))
  simpa using same

/-- Replay the log of one call. The host holds both arrays `keep` times. -/
def invoke (keep : List Nat) (p : Program) (id : Nat) (f : TypedFn) (c ws : List Nat) (n : Nat)
    (rows : Rows) : Option (Nat × Bool) :=
  replay Vector.available keep p Cursor.budget (begin id f (supply c ws) 1 2 n) rows

theorem verdictRows {keep : List Nat} (checked : Raw.Checked p fs) (target : p id = some f)
    (sig : f.signature.params = Admission.signature) (words : Raw.Events.Words c ws n) :
    (∃ rows, invoke keep p id f c ws n rows = some (ticks,yes)) ↔
      Raw.verdict p Cursor.budget (Storage.start f (params c ws n)) = some (ticks,yes) := by
  rw [← exact Vector.available keep checked target sig words (supplied c ws) (Nat.le_refl _)]
  constructor
  · rintro ⟨rows,ok⟩
    have log := collected ok []
    unfold verdict
    rw [← ranRows _ _ _ _ _ [],log]
    rfl
  · exact recover checked (Ready.start checked target sig words (supplied c ws))

def recorded (keep : List Nat) (p : Program) (id : Nat) (f : TypedFn) (calls : Calls) : Prop :=
  ∀ c ws n, Admission.Generated c ws n → calls c ws n (.ok (.returned (.bool true))) →
    ∃ rows ticks, invoke keep p id f c ws n rows = some (ticks,true)

theorem replayed (keep : List Nat) (checked : Raw.Checked p fs) (target : p id = some f)
    (sig : f.signature.params = Admission.signature) :
    recorded keep p id f calls ↔ Raw.covered p f calls := by
  rw [Raw.bounded checked (checked _ _ target).2 sig]
  constructor
  · intro all c ws n made called
    obtain ⟨rows,ticks,ran⟩ := all c ws n made called
    exact ⟨ticks,(verdictRows checked target sig (Raw.Events.words made)).mp ⟨rows,ran⟩⟩
  · intro all c ws n made called
    obtain ⟨ticks,done⟩ := all c ws n made called
    obtain ⟨rows,ran⟩ := (verdictRows (keep := keep) checked target sig (Raw.Events.words made)).mpr done
    exact ⟨rows,ticks,ran⟩

run_cmd do
  checkNativeProofAxioms ``collected
  checkNativeProofAxioms ``recover
  checkNativeProofAxioms ``faithful
  checkNativeProofAxioms ``onlyRows
  checkNativeProofAxioms ``verdictRows
  checkNativeProofAxioms ``replayed

end NativeProof.Frames.Flat
