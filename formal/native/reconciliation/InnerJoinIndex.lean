import InnerJoin
namespace NiuePay.InnerJoin
open OperandMachine
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
noncomputable section

structure Label where
  decoder : String
  ordinal : Nat
  target : String
  gated : Bool

def tag (d : Decoder) (i : Nat) : Label := ⟨d.name,i,d.target,d.gated⟩

def localLabels (d : Decoder) := (List.range d.count).map (tag d)

def labels (ds : List Decoder) := ds.flatMap localLabels

def child (d : Decoder) : Option InnerLengths.Row :=
  match d.family with
  | .single .. => none
  | .multiple cert => some cert.row

def contiguous : Nat → List Decoder → Bool
  | i, [] => i == 11235
  | i, d::ds => d.offset == i && contiguous (d.offset+d.count) ds

theorem local_length (d : Decoder) : (localLabels d).length = d.count := by
  simp [localLabels]

theorem line (d : Decoder) (i : Fin d.count) : (localLabels d)[i.val]? = some (tag d i.val) := by
  simp [localLabels,i.isLt]

theorem locate (ds : List Decoder) (first : Nat) (ok : contiguous first ds = true)
    (d : Decoder) (member : d ∈ ds) (i : Fin d.count) :
    first ≤ d.offset ∧ (labels ds)[d.offset+i.val-first]? = some (tag d i.val) := by
  induction ds generalizing first with
  | nil => contradiction
  | cons x xs ih =>
    simp only [contiguous, Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨rfl,good⟩ := ok
    change _ ∧ (localLabels x ++ labels xs)[_]? = _
    rcases List.mem_cons.mp member with head | tail
    · subst x
      have bound := i.isLt
      refine ⟨Nat.le_refl _,?_⟩
      rw [List.getElem?_append_left (by rw [local_length]; omega)]
      rw [show d.offset+i.val-d.offset=i.val by omega]
      exact line d i
    · obtain ⟨after,found⟩ := ih _ good tail
      refine ⟨by omega,?_⟩
      rw [List.getElem?_append_right (by rw [local_length]; omega),local_length]
      rwa [show d.offset+i.val-x.offset-x.count=d.offset+i.val-(x.offset+x.count) by omega]

theorem coordinate (ds : List Decoder) (ok : contiguous 0 ds = true)
    (d : Decoder) (member : d ∈ ds) (i : Fin d.count) :
    (labels ds)[d.offset+i.val]? = some (tag d i.val) :=
  (locate ds 0 ok d member i).2

theorem gated_at (ds : List Decoder) (ok : contiguous 0 ds = true)
    (gates : (labels ds).map Label.gated = OrderedSites.rows.map Prod.fst)
    (d : Decoder) (member : d ∈ ds) : Aligned d := by
  intro i
  have h := congrArg (fun xs : List Bool => xs[d.offset+i.val]?) gates
  simp only [List.getElem?_map,coordinate ds ok d member i,Option.map_some] at h
  have upper : d.offset+i.val < OrderedSites.rows.length := (position d i).isLt
  rw [List.getElem?_eq_getElem upper,Option.map_some] at h
  exact (Option.some.inj h).symm

theorem labeled (ds : List Decoder) (ok : contiguous 0 ds = true)
    (d : Decoder) (member : d ∈ ds) (i : Fin d.count) (r : Registers)
    (valid : OperandSites.atCall (lookup d i) r) :
    (labels ds)[d.offset+i.val]? = some (tag d i.val) ∧
      ∃ result, ∀ c, OperandSites.evaluate (lookup d i) r valid c = some result :=
  ⟨coordinate ds ok d member i, local_site d i r valid⟩

theorem entered (ds : List Decoder) (ok : contiguous 0 ds = true)
    (gate : (labels ds).map Label.gated = OrderedSites.rows.map Prod.fst)
    (d : Decoder) (member : d ∈ ds) (r : Registers) (l : Lengths)
    (i : Fin d.count) (hit : (select d r l false).2 = .call i.val)
    (valid : OperandSites.atCall (lookup d i) r) :
    (labels ds)[d.offset+i.val]? = some (tag d i.val) ∧
    (select d r l true).2 = .call i.val ∧
      ∃ vs, vs.length = (lookup d i).program.2.length ∧
        ∀ c, OperandSites.evaluate (lookup d i) r valid c = some (.invoke vs) :=
  ⟨coordinate ds ok d member i, selected d r l i (gated_at ds ok gate d member) hit valid⟩

#print axioms local_length
#print axioms line
#print axioms locate
#print axioms coordinate
#print axioms gated_at
#print axioms labeled
#print axioms entered
end
end NiuePay.InnerJoin
