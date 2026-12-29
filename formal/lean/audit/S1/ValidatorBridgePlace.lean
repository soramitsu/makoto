import DataStaticModel

/-! The zipped projection tests in makoto-validate. A coordinate in a
    Raw walk can consume two projections (a variant and a field), or be
    selected by different index names and range ends. Recover the
    projection comparison from the actual coordinates of a common path. -/
namespace Makoto.S1.ValidatorBridge.Paths
open Schema Raw.Full Raw.Full.Static
set_option autoImplicit false
set_option maxHeartbeats 4000000

def distinct : Proj → Proj → Bool
  | .Field i,.Field j | .Variant i,.Variant j => i != j
  | _,_ => false

def different (a b : List Proj) : Bool := (a.zip b).any fun (x,y) => distinct x y

def mayContain (a b : Place) : Bool :=
  a.localId == b.localId && decide (a.proj.length ≤ b.proj.length) && !different a.proj b.proj

inductive Relation where
  | disjoint | dynamic | nested
  deriving DecidableEq

def unequal : Proj → Proj → Relation
  | .Field _,.Field _ | .Variant _,.Variant _ => .disjoint
  | .Index _,.Index _ | .Index _,.Range .. | .Range ..,.Index _ | .Range ..,.Range .. => .dynamic
  | _,_ => .nested

/-- path_rel stops at the first unequal pair, even if two later
    projections are different fields. -/
def relation (a b : Place) : Relation :=
  if a.localId != b.localId then .disjoint
  else match (a.proj.zip b.proj).find? (fun (x,y) => decide (x ≠ y)) with
    | none => .nested
    | some (x,y) => unequal x y

def mentionsIndex (a : Place) (i : Nat) : Bool :=
  a.proj.any fun
    | .Index d => d == i
    | .Range d e => d == i || e == i
    | _ => false

variable {s t : Store} {root i n : Nat} {k : Kind} {a b : List Proj}
  {acc pi rho : List Nat} {v x y : Value} {q r : Place}

private theorem compatible (one : Opens s root acc k n a i) (two : Opens t root acc k n b i) :
    a.length = b.length ∧ ∀ xs ys, different (a ++ xs) (b ++ ys) = different xs ys := by
  unfold Opens at one two
  split at one <;> split at two <;>
    simp_all [Kind.row,different,distinct]

/-- Concrete prefix overlap forces syntactic containment. Equality of
    projection lengths in this situation is exactly equality of paths. -/
theorem common (one : Walk s root acc v a pi x) (two : Walk t root acc v b rho y)
    (overlap : pi <+: rho) :
    a.length ≤ b.length ∧ (a.length = b.length ↔ pi = rho) ∧ different a b = false := by
  induction one generalizing b rho y with
  | here =>
    cases two with
    | here => simp [different]
    | step opens =>
      rcases chunk opens with ⟨_,rfl⟩ | rfl | ⟨_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> simp [different]
  | step opens child rest ih =>
    cases two with
    | here => simp at overlap
    | step opens' child' rest' =>
      obtain ⟨rfl,le⟩ := List.cons_prefix_cons.mp overlap
      rw [child] at child'
      cases child'
      obtain ⟨len,eq,far⟩ := ih rest' le
      obtain ⟨same,keep⟩ := compatible opens opens'
      simp [List.length_append,same,keep,len,eq,far]

theorem contains (same : q.localId = r.localId)
    (one : Walk s root acc v q.proj pi x) (two : Walk t root acc v r.proj rho y)
    (overlap : pi <+: rho) : mayContain q r = true := by
  obtain ⟨len,_,eq⟩ := common one two overlap
  simp [mayContain,same,len,eq]

private theorem apartFirst (far : relation q r = .disjoint) (same : q.localId = r.localId) :
    different q.proj r.proj = true := by
  simp only [relation,same,bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at far
  split at far <;> try contradiction
  rename_i a b found
  have selected := List.find?_some found
  have diff : a ≠ b := of_decide_eq_true selected
  refine List.any_eq_true.mpr ⟨(a,b),List.mem_of_find?_eq_some found,?_⟩
  cases a <;> cases b <;> simp_all [unequal,distinct]

private theorem symmetric : different a b = different b a := by
  induction a generalizing b with
  | nil => simp [different]
  | cons x xs ih =>
    cases b with
    | nil => simp [different]
    | cons y ys =>
      have eq : distinct x y = distinct y x := by cases x <;> cases y <;> simp [distinct,bne_comm]
      change (distinct x y || different xs ys) = (distinct y x || different ys xs)
      rw [ih,eq]

theorem excludes (far : relation q r = .disjoint) (same : q.localId = r.localId) :
    mayContain q r = false ∧ mayContain r q = false := by
  have diff := apartFirst far same
  have rev := symmetric (a := r.proj) (b := q.proj)
  simp [mayContain,rev,diff]

theorem separated (far : relation q r = .disjoint) (same : q.localId = r.localId)
    (one : Walk s root acc v q.proj pi x) (two : Walk t root acc v r.proj rho y) :
    ¬pi <+: rho ∧ ¬rho <+: pi := by
  obtain ⟨ab,ba⟩ := excludes far same
  exact ⟨fun h => Bool.noConfusion (ab.symm.trans (contains same one two h)),
    fun h => Bool.noConfusion (ba.symm.trans (contains same.symm two one h))⟩

theorem indexStable (one : Walk s root acc v q.proj pi x)
    (stable : ∀ d, mentionsIndex q d = true → Agree s t d) : Walk t root acc v q.proj pi x :=
  carried one stable

#print axioms common
#print axioms contains
#print axioms separated
#print axioms indexStable
end Makoto.S1.ValidatorBridge.Paths
