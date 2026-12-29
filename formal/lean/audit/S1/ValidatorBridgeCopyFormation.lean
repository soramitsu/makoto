import ValidatorBridgeCopy

/-! The two E0901 premises for every Copy record. These ensure that
    checking a record by its flag alone remains sound for all nested
    field types, even through names that refer back to the record. -/
namespace Makoto.S1.ValidatorBridge.Linearity.Copy
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

variable {p : Program} {t u : Ty} {n m i j fuel : Nat} {ids : List Nat}

def formed (p : Program) : Bool :=
  p.types.all fun
    | .Struct d => !d.copy || (!d.linear && d.fields.all fun f => check p f.ty)
    | _ => true

theorem flags {d : StructDef} (table : formed p = true)
    (found : p.types[i]? = some (.Struct d)) (yes : d.copy = true) :
    d.linear = false ∧ ∀ f ∈ d.fields, check p f.ty = true := by
  have rule := List.all_eq_true.mp table _ (List.mem_of_getElem? found)
  simpa [yes] using rule

theorem allowedOf (copy : check p t = true) : allowed p t = true := by
  obtain ⟨_,proof⟩ := check_iff.mp copy
  cases proof with
  | stop ok | follow ok => exact ok

theorem nested (copy : check p t = true) (tag : inspect t = some i) :
    ∀ u ∈ row p i, check p u = true := by
  obtain ⟨_,proof⟩ := check_iff.mp copy
  cases proof with
  | stop _ none => rw [none] at tag; contradiction
  | follow _ eq children =>
    rw [tag] at eq
    cases eq
    exact fun u member => check_iff.mpr ⟨_,children u member⟩

theorem head (table : formed p = true) (ok : allowed p t = true) :
    marked p t = false ∧ ∀ i, key t = some i →
      inspect t = some i ∨ ∀ u ∈ row p i, check p u = true := by
  induction t <;> simp only [allowed] at ok <;> try contradiction
  case Struct i =>
    split at ok <;> try contradiction
    rename_i d atI
    obtain ⟨no,children⟩ := flags table atI ok
    constructor
    · simp [marked,peel,atI,no]
    intro j keyAt
    change some i = some j at keyAt
    cases keyAt
    right
    intro u member
    simp only [row,atI,List.mem_map] at member
    obtain ⟨f,inside,rfl⟩ := member
    exact children f inside
  case Option _ ih | Array _ _ ih => exact ih ok
  all_goals simp [marked,peel,key,inspect]

theorem child (table : formed p = true) (copy : check p t = true)
    (keyAt : key t = some i) (member : u ∈ row p i) : check p u = true := by
  rcases (head table (allowedOf copy)).2 i keyAt with tag|children
  · exact nested copy tag u member
  exact children u member

theorem disjoint (table : formed p = true) (copy : check p t = true) :
    Linearity.check p t = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨_,path⟩ := Linearity.check_iff.mp yes
  clear yes
  induction path with
  | direct some => exact Bool.false_ne_true ((head table (allowedOf copy)).1.symm.trans some)
  | step tag member _ ih => exact ih (child table copy tag member)

#print axioms disjoint
end Makoto.S1.ValidatorBridge.Linearity.Copy
