import FrameSlotStep

/-! Acceptance needs a source history with local storage-aware steps.
    Unobservable host actions may stutter. The proof derives the
    complete indexed run at its fixed budget without an assumed
    initial-to-final agreement or a supplied iteration count. -/

namespace NativeProof.Frames.Storage
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 800000

open RuntimeRefinement HostMatrixSource

def driver (p : Program) (f : TypedFn) : Driver Machine where
  initial := fun c w n x => x = start f (params c w n)
  advance := fun x y => x = y ∨ next p x = some y
  finish := fun x => ∃ n finals, x = .returned n (.flag true) finals

variable {p : Program} {f : TypedFn} {x : Machine} {calls : Calls}
    {id aid pid gid : Nat} {rows : List (List Coeff)} {ws : List Weight}

theorem history (h : Terminates (driver p f) x) :
    ∃ fuel n finals, Cursor.execute p fuel x.project = some (n,.flag true,finals) := by
  induction h with
  | endAt yes =>
    obtain ⟨n,finals,rfl⟩ := yes
    exact ⟨0,n,view finals,rfl⟩
  | next go _ ih =>
    rcases go with same | step
    · rw [same]
      exact ih
    obtain ⟨fuel,n,finals,ran⟩ := ih
    refine ⟨fuel+1,n,finals,?_⟩
    have projected := advance step
    cases src : Machine.project _ with
    | returned =>
      rw [src] at projected
      cases projected
    | active =>
      rw [src] at projected
      simp [Cursor.execute,projected,ran]

/-- Only calls on transported matrix inputs must be covered. -/
def covered (p : Program) (f : TypedFn) (calls : Calls) : Prop :=
  observed (driver p f) (Admission.trim calls)

theorem agrees (seen : covered p f calls) : Cursor.agrees p f calls := by
  intro c w n generated yes
  obtain ⟨x,init,completed⟩ := seen c w n ⟨generated,yes⟩
  obtain ⟨fuel,ticks,finals,ran⟩ := history completed
  change x = start f (params c w n) at init
  rw [init,initial] at ran
  exact ⟨ticks,finals,Cursor.fixed (fuel := fuel) ran⟩

/-- It suffices to expose the slot contents, storage tags, frame links
    and active continuations of a source execution. -/
structure Projection {α : Type} (source : Driver α) (p : Program) (f : TypedFn) where
  state : α → Machine
  start : ∀ c w n x, Admission.Generated c w n → source.initial c w n x →
    (driver p f).initial c w n (state x)
  step : ∀ x y, source.advance x y → (driver p f).advance (state x) (state y)
  finish : ∀ x, source.finish x → (driver p f).finish (state x)

theorem localSteps {α : Type} {source : Driver α}
    (proj : Projection source p f) (seen : observed source calls) : covered p f calls := by
  intro c w n yes
  obtain ⟨x,init,completed⟩ := seen c w n yes.2
  refine ⟨proj.state x,proj.start _ _ _ _ yes.1 init,?_⟩
  clear init
  induction completed with
  | endAt yes => exact .endAt (proj.finish _ yes)
  | next step _ ih => exact .next (proj.step _ _ step) ih

theorem production (target : p id = some f) (sig : f.signature.params = Admission.signature)
    (entry : erased p id = some (Matrix.compiled aid pid gid))
    (source : covered p f calls) (ok : Host calls rows ws (.ok true)) :
    RuntimeVerdict.defaultCheck p id rows ws = some true :=
  Cursor.production target sig entry (agrees source) ok

theorem sound (target : p id = some f) (sig : f.signature.params = Admission.signature)
    (entry : erased p id = some (Matrix.compiled aid pid gid))
    (adder : erased p aid = some Addition.compiled)
    (product : erased p pid = some (Product.compiled aid))
    (cmp : erased p gid = some Comparison.compiled)
    (source : covered p f calls) (xs : List Int)
    (width : ∀ row ∈ rows, row.length = xs.length + 1)
    (ok : Host calls rows ws (.ok true)) :
    ¬ (∀ row ∈ rows, 0 ≤ value (HostMatrix.sourceRow row) xs) :=
  Cursor.sound target sig entry adder product cmp (agrees source) xs width ok

run_cmd do
  checkNativeProofAxioms ``advance
  checkNativeProofAxioms ``agrees
  checkNativeProofAxioms ``localSteps
  checkNativeProofAxioms ``production
  checkNativeProofAxioms ``sound

end NativeProof.Frames.Storage
