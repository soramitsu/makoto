import audit.NativeProof.AffineStorage
import audit.NativeProof.TracedSequenceEquality

namespace NativeProof.SparseGoal
open BinderRead BinderTrace StorageColumns ScalarNodes

/-- The ordinal of a cached binder is its dense coordinate. BTreeMap::values()
visits the positions in declaration order when serializing the certificate. -/
def slots (s : State) : Entries := s.used.zipIdx 1

def projectedColumns (s : State) := columns (slots s)

theorem slot_order (s : State) (width : Nat) (fits : s.used.length ≤ width) :
    (projectedColumns s).Perm ((List.range' 1 width).filter (kept s.used.length)) := by
  have denseSlots : dense (slots s) := by simp [dense,slots]
  simpa [projectedColumns,slots] using projection_order (slots s) width denseSlots (by simpa [slots] using fits)

def storage (xs : List Int) (i : Nat) : Int := xs[i-1]?.getD 0

theorem original_columns (xs : List Int) : (List.range' 1 xs.length).map (storage xs) = xs := by
  apply List.ext_getElem
  · simp
  · intro i hi inside
    simp [List.getElem_range',storage,List.getElem?_eq_getElem inside]

/-- A finite graph exported by the host can be checked for unused columns
before comparison, independently of the proof search and the emitted branches. -/
def rowSupport (used : Nat) (cells : List Int) : Bool := (cells.drop (used+1)).all (· == 0)

def supported (used : Nat) (g : ScalarConstruction.Graph (List Int)) : Bool :=
  g.all fun | .atom cells => rowSupport used cells | _ => true

theorem graph_rows (used : Nat) (g : ScalarConstruction.Graph (List Int)) (ok : supported used g = true) :
    Scheduler.AtomRows used (StructuralProjection.graphMap Prefix.rowOf g) := by
  intro i r found
  simp only [StructuralProjection.graphMap,List.getElem?_map,Option.map_eq_some_iff] at found
  obtain ⟨q,node,eq⟩ := found
  have checked := List.all_eq_true.mp ok q (List.mem_of_getElem? node)
  cases q <;> try cases eq
  case atom row =>
    change rowSupport used row = true at checked
    apply StorageColumns.built_of_support
    intro j past
    cases digit : row[j]? with
    | none => simp [Prefix.rowOf,digit]
    | some v =>
      have atTail : (row.drop (used+1))[j-(used+1)]? = some v := by
        simpa [List.getElem?_drop, show used+1+(j-(used+1))=j by omega] using digit
      have zero := List.all_eq_true.mp checked v (List.mem_of_getElem? atTail)
      simpa [Prefix.rowOf,digit] using zero

end NativeProof.SparseGoal
