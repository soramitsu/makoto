import FrameRefinement

/-! Transported matrices need no separate argument admission assumption.
    This also covers all-zero weight vectors, where the host emits two
    empty slices and the positive row count of MatrixWire.Input is absent. -/
namespace NativeProof.Frames.Admission
open RuntimeTrace RuntimeMachine TypeErasure RuntimeRefinement RuntimeEntry HostMatrixSource
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {rows : List (List Coeff)} {ws : List Weight} {c w : List Nat} {n : Nat}
    {p : Program} {id aid pid gid : Nat} {f : TypedFn}

def signature : List (Mode × Ty) := [(.shared,.slice), (.shared,.slice), (.value,.size)]

theorem fits (made : build rows ws = .invoke c w n) :
    (∀ x ∈ c, x < 2^64) ∧ (∀ x ∈ w, x < 2^64) ∧ n < 2^64 := by
  obtain ⟨_,_,limit,_,weights,cells⟩ := HostMatrix.dispatch rows ws made
  have nonempty : 1 ≤ rows.length := by
    cases rows with
    | nil => cases made
    | cons => simp
  have bound := Nat.le_trans (Nat.mul_le_mul_right n nonempty) limit
  have size : n < 2^64 := by simp only [Nat.one_mul] at bound; omega
  by_cases zero : w = []
  · have empty : MatrixTransport.picked (HostMatrix.original (rows.zip ws)) = [] :=
      List.map_eq_nil_iff.mp (weights.symm.trans zero)
    rw [cells,empty,zero]
    exact ⟨by simp [MatrixTransport.flatten], by simp, size⟩
  · obtain ⟨input,rfl,rfl,_⟩ := HostMatrix.as_input rows ws made zero
    exact ⟨input.dataWords,input.weightWords,size⟩

theorem admit (made : build rows ws = .invoke c w n) (sig : f.signature.params = signature) :
    admitted f (params c w n) = true := by
  obtain ⟨cw,ww,size⟩ := fits made
  simp [admitted,sig,params,signature,RuntimeEval.hasType]
  exact ⟨cw,ww,rfl,.inl ⟨rfl,size⟩⟩

def frameSize : Nat := (Matrix.compiled 0 0 0).count

theorem locals (slot : p id = some f) (entry : erased p id = some (Matrix.compiled aid pid gid)) :
    f.locals.length = frameSize := by
  rw [erased,slot,Option.map_some] at entry
  exact congrArg CoreExec.Fn.count (Option.some.inj entry)

def Generated (c w : List Nat) (n : Nat) :=
  ∃ rows ws, build rows ws = .invoke c w n

def trim (calls : Calls) : Calls := fun c w n o => Generated c w n ∧ calls c w n o

theorem host {calls : Calls} {o : Except Unit Bool} :
    Host (trim calls) rows ws o ↔ Host calls rows ws o := by
  cases made : build rows ws with
  | reject | limit => simp [Host,made]
  | invoke c w n =>
    have generated : Generated c w n := ⟨_,_,made⟩
    simp [Host,made,trim,generated]

variable {α : Type} {driver : Driver α} {calls : Calls}

/-- Agreement with the initial frame layout is required only for
    arguments that the host actually constructs. -/
structure Placement (driver : Driver α) (p : Program) (f : TypedFn) where
  state : α → State
  start : ∀ c w n x, Generated c w n → driver.initial c w n x →
    state x = .live 0 [] (RuntimeFrame.setup frameSize (params c w n)) [.block f.body]
  advance : ∀ x y, driver.advance x y → Progress p (state x) (state y)
  finish : ∀ x, driver.finish x → ∃ used finals, state x = .done used [] finals (.flag true)

def restrict (driver : Driver α) : Driver α :=
  { driver with initial := fun c w n x => Generated c w n ∧ driver.initial c w n x }

theorem seen (observations : observed driver calls) : observed (restrict driver) (trim calls) := by
  intro c w n yes
  obtain ⟨x,start,ran⟩ := observations c w n yes.2
  refine ⟨x,⟨yes.1,start⟩,?_⟩
  clear start
  induction ran with
  | endAt done => exact .endAt done
  | next go _ ih => exact .next go ih

def project (placement : Placement driver p f) (slot : p id = some f)
    (sig : f.signature.params = signature) (entry : erased p id = some (Matrix.compiled aid pid gid)) :
    Projection (restrict driver) p id where
  state := placement.state
  start := by
    intro c w n x init
    obtain ⟨generated,initial⟩ := init
    have start := placement.start c w n x generated initial
    obtain ⟨_,_,made⟩ := generated
    refine ⟨f,slot,?_,admit made sig,?_⟩
    · rw [locals slot entry]
      exact Nat.le_of_ble_eq_true rfl
    · rw [locals slot entry]
      exact start
  advance := placement.advance
  finish := placement.finish

theorem production (placement : Placement driver p f) (slot : p id = some f)
    (sig : f.signature.params = signature) (entry : erased p id = some (Matrix.compiled aid pid gid))
    (observations : observed driver calls) (yes : Host calls rows ws (.ok true)) :
    RuntimeVerdict.defaultCheck p id rows ws = some true :=
  atLimits (paths (project placement slot sig entry) (seen observations)) _ _ (host.mpr yes)

run_cmd do
  checkNativeProofAxioms ``admit
  checkNativeProofAxioms ``locals
  checkNativeProofAxioms ``host
  checkNativeProofAxioms ``production

end NativeProof.Frames.Admission
