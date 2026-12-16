import audit.NativeProof.MapCancel

/-! Each map update writes an optional value. The Rust recognizer checks
    syntactic identity of the base, keys, and optional values, and checks
    the entire premise needed for commutation or absence. These equations
    use the actual function representation of Makoto.V2.Map. -/

namespace NativeProof.MapUpdates
open Makoto.V2 NativeProof.MapCancel
open scoped Classical

variable {K V : Type}

theorem commute (m : K → Option V) (k q : K) (v w : Option V) (distinct : k ≠ q) :
    write (write m k v) q w = write (write m q w) k v := by
  funext j
  change Map.get (write (write m k v) q w) j = Map.get (write (write m q w) k v) j
  by_cases h : j = k
  · subst j
    simp only [readWrite, if_neg distinct]
  · simp only [readWrite, if_neg h]

theorem shadow (m : K → Option V) (k : K) (v w : Option V) :
    write (write m k v) k w = write m k w := by
  funext j
  change Map.get (write (write m k v) k w) j = Map.get (write m k w) j
  by_cases h : j = k <;> simp [readWrite, h]

theorem removeAbsent (m : K → Option V) (k : K)
    (missing : ¬ Set.contains (Map.dom m) k = true) : Map.remove m k = m := by
  have erase := (cancelIff m k none none).mpr ((absent m k).mp missing)
  exact (shadow m k none none).symm.trans erase

/-- The two binder names in an equation can denote the same key. -/
theorem missingPremise :
    ∃ (m : Int → Option Int) (k q : Int),
      Map.insert (Map.insert m k 1) q 2 ≠ Map.insert (Map.insert m q 2) k 1 := by
  refine ⟨fun _ => none, 0, 0, ?_⟩
  intro h
  have atKey := congrFun h 0
  simp [Map.insert] at atKey

end NativeProof.MapUpdates
