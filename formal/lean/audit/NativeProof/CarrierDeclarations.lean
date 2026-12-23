import audit.NativeProof.CarrierDefaults

/-! Resolve actual type-table identifiers in dependency-ready order. The
environment records field order and name along with the witness needed to
instantiate the fresh-payload and ground-read theorems. -/
namespace NativeProof.CarrierDeclarations
open CarrierDefaults

inductive Ref where
  | unit | boolean | machineInt (kind : Nat) | bigInt | bigUint | mathInt | mathNat
  | array (element : Ref) (length : Nat) | slice (element : Ref) | seq (element : Ref)
  | vector (element : Ref) | boxed (element : Ref) | shared (element : Ref)
  | mutex (element : Ref) | atomic (element : Ref) | task (element : Ref)
  | option (element : Ref) | named (id : Nat)

abbrev Qualified := {t : Shape // valid t}
abbrev Table := List (Nat × Qualified)

def resolve (table : Table) : Ref → Option Qualified
  | .unit => some ⟨.unit,trivial⟩
  | .boolean => some ⟨.boolean,trivial⟩
  | .machineInt k => some ⟨.machineInt k,trivial⟩
  | .bigInt => some ⟨.bigInt,trivial⟩
  | .bigUint => some ⟨.bigUint,trivial⟩
  | .mathInt => some ⟨.mathInt,trivial⟩
  | .mathNat => some ⟨.mathNat,trivial⟩
  | .named i => table.lookup i
  | .array e n => do let t ← resolve table e; return ⟨.array t.val n,t.property⟩
  | .slice e => do let t ← resolve table e; return ⟨.slice t.val,t.property⟩
  | .seq e => do let t ← resolve table e; return ⟨.seq t.val,t.property⟩
  | .vector e => do let t ← resolve table e; return ⟨.vector t.val,t.property⟩
  | .boxed e | .shared e => resolve table e
  | .mutex _ | .atomic _ | .task _ => some ⟨.unit,trivial⟩
  | .option e => do let t ← resolve table e; return ⟨.option t.val,t.property⟩

def fields (table : Table) : List (String × Ref) → Option {fs : Fields // validFields fs}
  | [] => some ⟨.nil,trivial⟩
  | (key,ref)::rest => do
    let t ← resolve table ref
    let tail ← fields table rest
    return ⟨.cons key t.val tail.val, t.property, tail.property⟩

inductive Declaration where
  | enumeration (id : Nat) (name : String) (variants : List String)
  | record (id : Nat) (name : String) (fields : List (String × Ref))
  | refinement (id : Nat) (base : Ref)

/-- Refinements populate the type environment by raw base-carrier erasure.
Only structs and enums introduce named types in the emitted Lean module. -/
def insert (table : Table) : Declaration → Option Table
  | .enumeration _ _ [] => none
  | .enumeration i name (v::vs) =>
    some ((i,⟨.enumeration name (v::vs), by simp [valid]⟩)::table)
  | .record i name fs => do
    let r ← fields table fs
    return (i,⟨.record name r.val,r.property⟩)::table
  | .refinement i base => do
    let t ← resolve table base
    return (i,⟨.refined t.val,t.property⟩)::table

def qualified (decls : List Declaration) (ref : Ref) : Option Qualified := do
  let table ← decls.foldlM insert []
  resolve table ref

theorem no_empty_enum (table : Table) (id : Nat) (n : String) :
    insert table (.enumeration id n []) = none := rfl

/-- The explicit type/default comes just from the resolved original schema.
No independently supplied instance of this result carrier is required. -/
theorem qualified_default {t : Shape} (h : (qualified ds ref).map Subtype.val = some t) :
    ∃ good : valid t, ∀ d r v n, ground t d r = some (v,n) →
      (instanceOf t good).default = v := by
  obtain ⟨w,_,e⟩ := Option.map_eq_some_iff.mp h
  subst t
  exact ⟨w.property, fun _ _ v _ ok => ground_default _ w.property v ok⟩

theorem qualified_payload {t : Shape} (h : (qualified ds ref).map Subtype.val = some t)
    (o : Option (Value t)) :
    allocatedPayload t = t ∧ ∃ (tag : Prop) (p : Value t), (o = none ↔ ¬tag) ∧
      (∀ x, o = some x ↔ tag ∧ x=p) := by
  obtain ⟨good,_⟩ := qualified_default h
  exact records_parts t good o

end NativeProof.CarrierDeclarations
