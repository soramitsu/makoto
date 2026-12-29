import FrameStep

/-! Finite executions of the indexed machine refine the guarded
    interpreter. The remaining source premise concerns only accepting
    host invocations with arguments produced by the real matrix builder. -/

namespace NativeProof.Frames.Cursor
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 800000


open RuntimeMachine RuntimeRefinement HostMatrixSource

/-- Fuel counts outer driver iterations. A free pop consumes one such
    iteration. A return to a caller and its writeback share one. -/
def execute (p : Program) : Nat → Machine → Option (Nat × Value × Slots)
  | _, .returned n v finals => some (n,v,finals)
  | 0, .active _ _ => none
  | fuel+1, machine@(.active _ _) => do
    let y ← next p machine
    execute p fuel y

variable {p : Program} {fuel n id : Nat} {machine : Machine} {x : State}
    {v : Value} {finals : Slots} {f : TypedFn} {args : List Value}

theorem history (before : Matches machine x)
    (ran : execute p fuel machine = some (n,v,finals)) :
    Run p maxSteps maxDepth v n x := by
  induction fuel generalizing machine x with
  | zero =>
    cases before with
    | live => cases ran
    | done => cases Option.some.inj ran; exact .finish
  | succ fuel ih =>
    cases machine with
    | returned =>
      cases before
      cases Option.some.inj ran
      exact .finish
    | active =>
      simp only [execute,Option.bind_eq_bind,Option.bind_eq_some_iff] at ran
      obtain ⟨y,go,rest⟩ := ran
      obtain ⟨_,after,step⟩ := advance before go
      exact prepend (progress step) (ih after rest)

/-- Once the pending work has been paid for, extra iterations can
    neither rescue a rejection nor alter an answer. -/
theorem stable (before : Matches machine x) (enough : clock x ≤ fuel) (extra : Nat) :
    execute p (fuel + extra) machine = execute p fuel machine := by
  induction fuel generalizing machine x with
  | zero =>
    cases machine with
    | returned => simp [execute]
    | active ticks frames =>
      cases go : next p (.active ticks frames) with
      | none => cases extra <;> simp [execute,go]
      | some y =>
        obtain ⟨_,_,step⟩ := advance before go
        have := charged step
        omega
  | succ fuel ih =>
    rw [Nat.succ_add]
    cases machine with
    | returned => simp [execute]
    | active ticks frames =>
      cases go : next p (.active ticks frames) with
      | none => simp [execute,go]
      | some y =>
        obtain ⟨_,after,step⟩ := advance before go
        have := charged step
        simpa [execute,go] using ih after (by omega)

def budget : Nat := 5 * maxSteps + 1

theorem bounded (p : Program) (f : TypedFn) (args : List Value) (extra : Nat) :
    execute p (budget + extra) (start f args) = execute p budget (start f args) := by
  exact stable (machine := start f args) (fuel := budget) (.live .base) (Nat.le_refl _) extra

/-- Every successful run, however it was scheduled, is recovered at
    the uniform bound. In particular, no witness for fuel is needed. -/
theorem fixed (ran : execute p fuel (start f args) = some (n,v,finals)) :
    execute p budget (start f args) = some (n,v,finals) := by
  suffices longer : ∀ {machine : Machine} {fuel : Nat} (extra : Nat),
      execute p fuel machine = some (n,v,finals) →
      execute p (fuel + extra) machine = some (n,v,finals) by
    rw [← bounded p f args fuel,Nat.add_comm]
    exact longer budget ran
  intro machine fuel extra ok
  induction fuel generalizing machine with
  | zero =>
    cases machine with
    | active => cases ok
    | returned => simpa [execute] using ok
  | succ fuel ih =>
    rw [Nat.succ_add]
    cases machine with
    | returned => simpa [execute] using ok
    | active =>
      simp only [execute,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok ⊢
      obtain ⟨y,step,result⟩ := ok
      exact ⟨y,step,ih result⟩

theorem fromStart (target : p id = some f) (fits : args.length ≤ f.locals.length)
    (checked : admitted f args = true)
    (ran : execute p fuel (start f args) = some (n,v,finals)) :
    Entry p maxSteps maxDepth id args v n := by
  refine ⟨f,target,by decide,fits,checked,?_⟩
  exact history (.live .base) ran

theorem report {b : Bool} (target : p id = some f) (fits : args.length ≤ f.locals.length)
    (checked : admitted f args = true)
    (ran : execute p fuel (start f args) = some (n,.flag b,finals)) :
    ∃ r, invoke p (2*maxSteps + 1) maxDepth maxSteps id args none = some r ∧
      r.verdict = b ∧ r.steps = n :=
  simulate (fromStart target fits checked ran) _ (Nat.le_refl _)

variable {aid pid gid : Nat} {calls : Calls} {rows : List (List Coeff)} {ws : List Weight}

/-- Source correspondence still needed between Rust and this executable
    semantics. No per-step projection law or slot-stack invariant is
    supplied by the caller. -/
def agrees (p : Program) (f : TypedFn) (calls : Calls) : Prop :=
  ∀ c w cols, Admission.Generated c w cols →
    calls c w cols (.ok (.returned (.bool true))) →
    ∃ n finals, execute p budget (start f (params c w cols)) = some (n,.flag true,finals)

theorem paths (target : p id = some f) (sig : f.signature.params = Admission.signature)
    (entry : erased p id = some (Matrix.compiled aid pid gid))
    (source : agrees p f calls) : accepted p id (Admission.trim calls) := by
  intro c w cols yes
  obtain ⟨generated,ok⟩ := yes
  obtain ⟨_,_,ran⟩ := source c w cols generated ok
  obtain ⟨_,_,made⟩ := generated
  refine ⟨_,fromStart (fuel := budget) target ?_ (Admission.admit made sig) ran⟩
  rw [Admission.locals target entry]
  exact Nat.le_of_ble_eq_true rfl

theorem production (target : p id = some f) (sig : f.signature.params = Admission.signature)
    (entry : erased p id = some (Matrix.compiled aid pid gid))
    (source : agrees p f calls) (ok : Host calls rows ws (.ok true)) :
    RuntimeVerdict.defaultCheck p id rows ws = some true :=
  atLimits (paths target sig entry source) _ _ (Admission.host.mpr ok)

theorem sound (target : p id = some f) (sig : f.signature.params = Admission.signature)
    (entry : erased p id = some (Matrix.compiled aid pid gid))
    (adder : erased p aid = some Addition.compiled)
    (product : erased p pid = some (Product.compiled aid))
    (cmp : erased p gid = some Comparison.compiled)
    (source : agrees p f calls) (xs : List Int)
    (width : ∀ row ∈ rows, row.length = xs.length + 1)
    (ok : Host calls rows ws (.ok true)) :
    ¬ (∀ row ∈ rows, 0 ≤ value (HostMatrix.sourceRow row) xs) :=
  refinement_suffices p id aid pid gid entry adder product cmp (Admission.trim calls)
    (refines (paths target sig entry source)) rows ws xs width (Admission.host.mpr ok)

run_cmd do
  checkNativeProofAxioms ``advance
  checkNativeProofAxioms ``bounded
  checkNativeProofAxioms ``fixed
  checkNativeProofAxioms ``report
  checkNativeProofAxioms ``production
  checkNativeProofAxioms ``sound

end NativeProof.Frames.Cursor
