import HostTypedDemandWitness

/-! Strict sequence carriers survive the exact subrange and update,
    retaining their size bound even when a tighter bound was inferred
    from the program. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {r : Table} {m : Meaning} {f : Func} {v : View}
    {e a b : Spec} {z : Binder} {i j : Nat} {x y : Int} {g : SpecFn}
    {ds : List Image} {xs : List Int} {c : Clause}
variable {t : Schema.Ty} {w : IntTy} {d : Image} {bs : List UInt8} {ids : List Nat}

theorem shortened (typed : Carrier p (.Seq t) d) :
    Carrier p (.Seq t)
      (.node .list (slice d.children 0 (d.children.length - 1))) := by
  cases typed with
  | @slice _ ys len all =>
    apply Fit.slice
    · intro _
      simp only [slice,Image.childrenNode,List.length_take,List.length_drop]
      have cap := len rfl
      omega
    intro item mem
    exact all item (List.mem_of_mem_drop (List.mem_of_mem_take mem))

theorem replaced (typed : Carrier p (.Seq (.Int .U8)) (row xs)) (good : Inside xs x) :
    Carrier p (.Seq (.Int .U8)) (row (slot xs x)) := by
  rw [← writeRow]
  have valid : ∀ item ∈ (row xs).children, Fit p true (.Int .U8) item := by
    generalize row xs = d at typed ⊢
    cases typed
    assumption
  have cap : (row xs).children.length ≤ most p (.Int .U8) := by
    generalize row xs = d at typed ⊢
    cases typed with | slice len _ => exact len rfl
  rw [WorkspaceModel.write8,replace,if_pos good.2.1.1]
  apply Fit.slice
  · intro _
    rw [List.length_set]
    exact cap
  intro item mem
  rcases List.mem_or_eq_of_mem_set mem with old|rfl
  · exact valid item old
  apply Fit.int
  intro _
  change decide (0 ≤ (x+1) % 256 ∧ (x+1) % 256 < 256) = true
  exact decide_eq_true (by omega)

theorem shorterLength (positive : d.children.length ≠ 0) :
    (slice d.children 0 (d.children.length - 1)).length < d.children.length := by
  simp only [slice,List.length_take,List.length_drop]
  omega

#print axioms shortened
#print axioms replaced
#print axioms shorterLength
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed
