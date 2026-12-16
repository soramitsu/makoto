import Makoto.V2

/-! Local soundness of map update cancellation. All occurrences of the
original map, key and saved payload must refer to the same values. The
checker is responsible for testing these identities in the source goal,
retaining the positive premise, and checking the unfolded restore body. -/

namespace NativeProof.MapCancel
open Makoto.V2
open scoped Classical

variable {K V A : Type}

/-- The source spelling `!m.contains_key(k)` tests the domain of the map. -/
theorem absent (m : K → Option V) (k : K) :
    (¬ Set.contains (Map.dom m) k = true) ↔ Map.get m k = none := by
  unfold Set.contains Map.dom Map.contains Map.get
  cases m k <;> simp

/-- An optional value encodes either of the two actual map operations. -/
noncomputable def write (m : K → Option V) (k : K) (v : Option V) : K → Option V :=
  match v with
  | some x => Map.insert m k x
  | none => Map.remove m k

theorem readWrite (m : K → Option V) (k j : K) (v : Option V) :
    Map.get (write m k v) j =
      (if j = k then v else Map.get m j) := by
  cases v <;> simp [write, Map.get, Map.insert, Map.remove]

/-- An update at this key leaves all other entries untouched. Thus equality
of the saved value to the prior lookup is both necessary and sufficient. -/
theorem cancelIff (m : K → Option V) (k : K) (first saved : Option V) :
    write (write m k first) k saved = m ↔ Map.get m k = saved := by
  constructor
  · intro eq
    have atKey := congrArg (fun t => Map.get t k) eq
    simpa only [readWrite, if_pos rfl] using atKey.symm
  · intro prior
    funext j
    change Map.get (write (write m k first) k saved) j = Map.get m j
    by_cases h : j = k
    · subst j
      simpa only [readWrite, if_pos rfl] using prior.symm
    · simp only [readWrite, if_neg h]

theorem restorePresent (m : K → Option V) (k : K) (v saved : V)
    (prior : Map.get m k = some saved) :
    Map.insert (Map.insert m k v) k saved = m ∧
    Map.insert (Map.remove m k) k saved = m :=
  ⟨(cancelIff m k (some v) (some saved)).mpr prior,
   (cancelIff m k none (some saved)).mpr prior⟩

theorem restoreAbsent (m : K → Option V) (k : K) (v : V)
    (prior : ¬ Set.contains (Map.dom m) k = true) :
    Map.remove (Map.insert m k v) k = m ∧
    Map.remove (Map.remove m k) k = m :=
  ⟨(cancelIff m k (some v) none).mpr ((absent m k).mp prior),
   (cancelIff m k none none).mpr ((absent m k).mp prior)⟩

/-- The two matches share the same option. Only the vector's element view
is saved. Neither its capacity nor any range premise enters the argument. -/
theorem restoreVector (m : K → Option (List A)) (k : K) (first : Option (List A))
    (prev : Option (Vec A))
    (prior : match prev with
      | some x => Map.get m k = some x.elems
      | none => ¬ Set.contains (Map.dom m) k = true) :
    (match prev with
      | some y => Map.insert (write m k first) k y.elems
      | none => Map.remove (write m k first) k) = m := by
  cases prev with
  | some x => exact (cancelIff m k first (some x.elems)).mpr prior
  | none => exact (cancelIff m k first none).mpr ((absent m k).mp prior)

/- Negative controls. A different key cannot undo an effective update.
A wrong value, a changed unrelated entry or the opposite membership test
each invalidate the respective equality. -/
theorem changedKey (m : K → Option V) (k j : K) (first saved : Option V)
    (different : j ≠ k) (changed : Map.get m k ≠ first) :
    write (write m k first) j saved ≠ m := by
  intro eq
  apply changed
  have atKey := congrArg (fun t => Map.get t k) eq
  simpa only [readWrite, if_neg (Ne.symm different), if_pos rfl] using atKey.symm

theorem changedValue (m : K → Option V) (k : K) (first saved : Option V)
    (wrong : Map.get m k ≠ saved) : write (write m k first) k saved ≠ m :=
  fun eq => wrong ((cancelIff m k first saved).mp eq)

theorem changedBase (m other : K → Option V) (k j : K) (first saved : Option V)
    (different : j ≠ k) (changed : Map.get other j ≠ Map.get m j) :
    write (write other k first) k saved ≠ m := by
  intro eq
  apply changed
  have atNeighbor := congrArg (fun t => Map.get t j) eq
  simpa only [readWrite, if_neg different] using atNeighbor

theorem wrongGuard (m : K → Option V) (k : K) (first : Option V)
    (present : Set.contains (Map.dom m) k = true) :
    Map.remove (write m k first) k ≠ m :=
  changedValue m k first none (fun missing => (absent m k).mpr missing present)

end NativeProof.MapCancel
