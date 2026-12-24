import BorrowLocals

/-! Read fixed array lengths from nominal field paths. The theorem
works for every field depth, array length, element type and typed value.
Reading succeeds even if unrelated locals have never been initialized. -/
namespace Makoto.S1.Loans.Nested.Borrow.Lengths
set_option autoImplicit false
set_option maxHeartbeats 3000000

structure Layout where
  names : List String
  width : Nat
  deriving DecidableEq

def locate (ts : Table) : List Proj → Schema.Ty → Option Layout
  | [],.Array _ n => some ⟨[],n⟩
  | .field i :: ps,.Struct k => do
    let .Struct d ← ts[k]? | none
    guard ((d.fields.map Schema.FieldDef.name).Nodup)
    let f ← d.fields[i]?
    let rest ← locate ts ps f.ty
    return ⟨("f_" ++ f.name) :: rest.names,rest.width⟩
  | _,_ => none

def layout (ts : Table) (ls : Slots) (p : Place) : Option Layout := do
  locate ts p.path (← localTy ls p.root)

variable {ts : Table} {ty : Schema.Ty} {x : Value} {ls : Slots}
  {ps : List Proj} {l : Layout} {s : Frame} {p : Place}

/-- Each successful path returns the actual array view and its typed
payload. No hypothesis about the runtime length is required. -/
theorem descendArray (success : locate ts ps ty = some l)
    (typed : Typed ts ty x) (s : Frame) (update : Value → Option Value) :
    ∃ v xs t, descend s ⟨x,update⟩ ps = some v ∧
      v.value = .array xs ∧ xs.length = l.width ∧ Typed ts (.Array t l.width) v.value := by
  induction ps generalizing l x ty update with
  | nil =>
    cases ty <;> try contradiction
    cases success
    cases typed with
    | array len all => exact ⟨_,_,_,rfl,rfl,len,.array len all⟩
  | cons pr ps ih =>
    cases pr <;> try contradiction
    rename_i i
    cases ty <;> try contradiction
    rename_i k
    rw [locate] at success
    obtain ⟨defn,seen,rest⟩ := Option.bind_eq_some_iff.mp success
    cases defn <;> try contradiction
    rename_i d
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨field,atField,tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨sub,found,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    cases typed with
    | @record _ actual vs here len good =>
      cases seen.symm.trans here
      have valid : i < vs.length := by
        rw [len]
        exact List.getElem?_eq_some_iff.mp atField |>.choose
      have present := List.getElem?_eq_getElem valid
      rw [descend]
      simp only [present,bind,Option.bind]
      exact ih found (good _ _ atField _ present) _

theorem size (matchPath : layout ts ls p = some l) (ok : Valid ts ls s)
    (live : (s p.root).isSome = true) : extent s p = some l.width := by
  obtain ⟨ty,decl,found⟩ := Option.bind_eq_some_iff.mp matchPath
  obtain ⟨x,seen⟩ := Option.isSome_iff_exists.mp live
  obtain ⟨v,xs,t,down,viewed,len,typed⟩ := descendArray found (ok _ _ _ decl seen) s some
  have allow := readable typed
  have elems : v.value.elems = some xs := by rw [viewed]; rfl
  simp [extent,readView,view,seen,down,allow,elems,len]

end Makoto.S1.Loans.Nested.Borrow.Lengths
