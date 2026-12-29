import FrameSimulation

/-! From a local projection of an accepting interpreter to the host
    refinement obligation. The projection laws for actual Rust states
    remain assumptions. A prefix of a source trace may have extra
    transitions that leave all projected state unchanged. -/
namespace NativeProof.Frames
open CoreExec RuntimeControl RuntimeTrace RuntimeFrame RuntimeMachine TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 800000

open RuntimeRefinement RuntimeEntry RuntimeVerdict HostMatrixSource

def params (cells weights : List Nat) (cols : Nat) : List Value :=
  [.words cells, .words weights, .number .size cols]

def accepted (p : Program) (id : Nat) (calls : Calls) : Prop :=
  ∀ c w n, calls c w n (.ok (.returned (.bool true))) →
    ∃ used, Entry p maxSteps maxDepth id (params c w n) (.flag true) used

theorem refines {p : Program} {id : Nat} {calls : Calls}
    (paths : accepted p id calls) : Refines p id calls := by
  intro c w n yes
  obtain ⟨_,run⟩ := paths c w n yes
  obtain ⟨_,ran,value,_⟩ := simulate run _ (Nat.le_refl _)
  exact ⟨_,_,_,_,ran,value⟩

theorem atLimits {p : Program} {id : Nat} {calls : Calls}
    (paths : accepted p id calls) (rows : List (List Coeff)) (ws : List Weight)
    (ok : Host calls rows ws (.ok true)) : defaultCheck p id rows ws = some true := by
  cases called : build rows ws with
  | reject | limit => simp [Host, called] at ok
  | invoke cells weights cols =>
    simp only [Host, called] at ok
    obtain ⟨o,observed,answer⟩ := ok
    have yes : o = .ok (.returned (.bool true)) := (accepting o).1 answer.symm
    subst yes
    obtain ⟨_,run⟩ := paths _ _ _ observed
    obtain ⟨report,ran,value,_⟩ := simulate run _ (Nat.le_refl _)
    unfold params at ran
    simp [defaultCheck,RuntimeVerdict.check,called,ran,value]

/-- Host-specific preparation and teardown may be folded into
    `initial` and `finish`. Only accepting completions matter. -/
structure Driver (α : Type) where
  initial : List Nat → List Nat → Nat → α → Prop
  advance : α → α → Prop
  finish : α → Prop

variable {α : Type} {p : Program} {id : Nat} {calls : Calls} {driver : Driver α}

inductive Terminates (driver : Driver α) : α → Prop where
  | endAt {x} (yes : driver.finish x) : Terminates driver x
  | next {x y} (go : driver.advance x y) (tail : Terminates driver y) : Terminates driver x

def observed (driver : Driver α) (calls : Calls) : Prop :=
  ∀ c w n, calls c w n (.ok (.returned (.bool true))) →
    ∃ x, driver.initial c w n x ∧ Terminates driver x

/-- `run_frames` can both pop the returning callee and restore
    its caller during a single iteration of the host loop. -/
inductive Progress (p : Program) : State → State → Prop where
  | same {x} : Progress p x x
  | one {x y} (go : Step p maxSteps maxDepth x y) : Progress p x y
  | pop {x y n top rest s v} (returned : Step p maxSteps maxDepth x (.done n (top::rest) s v))
      (restore : Step p maxSteps maxDepth (.done n (top::rest) s v) y) : Progress p x y

theorem prepend {x y : State} {used : Nat} {v : Value}
    (go : Progress p x y) (ran : Run p maxSteps maxDepth v used y) :
    Run p maxSteps maxDepth v used x := by
  cases go with
  | same => exact ran
  | one step => exact .next step ran
  | pop ret restore => exact .next ret (.next restore ran)

structure Projection (driver : Driver α) (p : Program) (id : Nat) where
  state : α → State
  start : ∀ c w n x, driver.initial c w n x →
    ∃ f, p id = some f ∧ (params c w n).length ≤ f.locals.length ∧
      admitted f (params c w n) = true ∧
      state x = .live 0 [] (setup f.locals.length (params c w n)) [.block f.body]
  advance : ∀ x y, driver.advance x y →
    Progress p (state x) (state y)
  finish : ∀ x, driver.finish x →
    ∃ used finals, state x = .done used [] finals (.flag true)

theorem history (project : Projection driver p id) {x : α} (ran : Terminates driver x) :
    ∃ used, Run p maxSteps maxDepth (.flag true) used (project.state x) := by
  induction ran with
  | endAt yes =>
    obtain ⟨used,finals,found⟩ := project.finish _ yes
    rw [found]
    exact ⟨_,.finish⟩
  | next go _ ih =>
    obtain ⟨used,ran⟩ := ih
    exact ⟨used,prepend (project.advance _ _ go) ran⟩

theorem paths (project : Projection driver p id) (seen : observed driver calls) :
    accepted p id calls := by
  intro c w n yes
  obtain ⟨x,init,ran⟩ := seen c w n yes
  obtain ⟨f,found,fits,ok,start⟩ := project.start c w n x init
  obtain ⟨used,path⟩ := history project ran
  rw [start] at path
  exact ⟨used,f,found,by decide,fits,ok,path⟩

theorem source (project : Projection driver p id) (seen : observed driver calls) :
    Refines p id calls := refines (paths project seen)

theorem sound (project : Projection driver p id) (seen : observed driver calls)
    (aid pid gid : Nat)
    (entry : erased p id = some (Matrix.compiled aid pid gid))
    (adder : erased p aid = some Addition.compiled)
    (product : erased p pid = some (Product.compiled aid))
    (cmp : erased p gid = some Comparison.compiled)
    (rows : List (List Coeff)) (ws : List Weight) (xs : List Int)
    (width : ∀ row ∈ rows, row.length = xs.length + 1)
    (ok : Host calls rows ws (.ok true)) :
    ¬ (∀ row ∈ rows, 0 ≤ value (HostMatrix.sourceRow row) xs) :=
  refinement_suffices p id aid pid gid entry adder product cmp calls (source project seen)
    rows ws xs width ok

run_cmd do
  checkNativeProofAxioms ``simulate
  checkNativeProofAxioms ``refines
  checkNativeProofAxioms ``atLimits
  checkNativeProofAxioms ``source
  checkNativeProofAxioms ``sound

end NativeProof.Frames
