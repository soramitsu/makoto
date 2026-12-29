import FrameSlotExact

/-! Keep storage tags through a finite execution, then project the
    final slots. The result includes the tick count and every output
    slot. Equality also covers a stuck state and exhausted fuel. -/

namespace NativeProof.Frames.Storage
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

open RuntimeRefinement

def evaluate (p : Program) : Nat → Machine → Option (Nat × Value × Locals)
  | _, .returned n v finals => some (n,v,finals)
  | 0, .active _ _ => none
  | fuel+1, x@(.active _ _) => do evaluate p fuel (← next p x)

def result (r : Nat × Value × Locals) : Nat × Value × Slots :=
  (r.1,r.2.1,view r.2.2)

theorem execution (p : Program) (fuel : Nat) (x : Machine) :
    (evaluate p fuel x).map result = Cursor.execute p fuel x.project := by
  induction fuel generalizing x with
  | zero => cases x <;> rfl
  | succ fuel ih =>
    cases x with
    | returned => rfl
    | active n frames =>
      rw [evaluate,Machine.project,Cursor.execute]
      change Option.map result ((next p (.active n frames)).bind (evaluate p fuel)) =
        (Cursor.next p (Machine.project (.active n frames))).bind (Cursor.execute p fuel)
      rw [← stepView]
      cases next p (.active n frames) with
      | none => rfl
      | some y => exact ih y

variable {p : Program} {f : TypedFn} {fuel n : Nat} {x y : Machine}
    {v : Value} {t : Slots} {finals : Locals} {calls : Calls}

theorem sameValues (same : x.project = y.project) :
    (evaluate p fuel x).map result = (evaluate p fuel y).map result := by
  rw [execution,execution,same]

theorem refused :
    evaluate p fuel x = none ↔ Cursor.execute p fuel x.project = none := by
  rw [← execution,Option.map_eq_none_iff]

theorem reconstruct (done : Cursor.execute p fuel x.project = some (n,v,t)) :
    ∃ s, evaluate p fuel x = some (n,v,s) ∧ view s = t := by
  rw [← execution,Option.map_eq_some_iff] at done
  obtain ⟨⟨m,b,s⟩,found,ends⟩ := done
  cases ends
  exact ⟨s,found,rfl⟩

theorem accepted (ok : evaluate p fuel x = some (n,.flag true,finals)) :
    Terminates (driver p f) x := by
  induction fuel generalizing x with
  | zero =>
    cases x with
    | active => cases ok
    | returned =>
      cases Option.some.inj ok
      exact .endAt ⟨_,_,rfl⟩
  | succ fuel ih =>
    cases x with
    | returned =>
      cases Option.some.inj ok
      exact .endAt ⟨_,_,rfl⟩
    | active =>
      simp only [evaluate,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨state,moved,done⟩ := ok
      exact .next (.inr moved) (ih done)

theorem complete :
    Terminates (driver p f) x ↔ ∃ fuel n t, Cursor.execute p fuel x.project = some (n,.flag true,t) := by
  refine ⟨history,?_⟩
  rintro ⟨_,_,_,done⟩
  obtain ⟨_,ran,_⟩ := reconstruct done
  exact accepted ran

theorem equivalence : covered p f calls ↔ Cursor.agrees p f calls := by
  refine ⟨agrees,?_⟩
  intro seen c w n yes
  obtain ⟨ticks,slots,run⟩ := seen c w n yes.1 yes.2
  refine ⟨start f (params c w n),rfl,complete.mpr ⟨Cursor.budget,ticks,slots,?_⟩⟩
  rw [initial]
  exact run

run_cmd do
  checkNativeProofAxioms ``execution
  checkNativeProofAxioms ``sameValues
  checkNativeProofAxioms ``reconstruct
  checkNativeProofAxioms ``equivalence

end NativeProof.Frames.Storage
