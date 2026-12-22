import NestedLoanBatch

/-! An optional static refinement over the actual Schema type table.
No claim about the complete type checker is needed. Field types are
looked up by nominal type id and field position. The fragment includes
nested fixed arrays, slices, vectors, structs and machine scalars. -/
namespace Makoto.S1.Loans.Nested
open Regions

abbrev Table := List Schema.TypeDef

inductive Typed (types : Table) : Schema.Ty → Value → Prop
  | unit : Typed types .Unit .unit
  | bool {b} : Typed types .Bool (.scalar (.flag b))
  | int {t n} : (Mixed.machine t).Fits n →
      Typed types (.Int t) (.num (Mixed.machine t) n)
  | record {id d} {xs : List Value} : types[id]? = some (.Struct d) →
      xs.length = d.fields.length →
      (∀ (i : Nat) (f : Schema.FieldDef), d.fields[i]? = some f → ∀ x, xs[i]? = some x → Typed types f.ty x) →
      Typed types (.Struct id) (.record id xs)
  | array {t n} {xs : List Value} : xs.length = n →
      (∀ x ∈ xs, Typed types t x) → Typed types (.Array t n) (.array xs)
  | vector {t cap} {xs : List Value} : xs.length ≤ cap →
      (∀ x ∈ xs, Typed types t x) → Typed types (.Vec t) (.vector xs cap)
  | slice {t xs} : (∀ x ∈ xs, Typed types t x) → Typed types (.Slice t) (.array xs)

inductive Elements : Schema.Ty → Schema.Ty → Prop
  | array {t n} : Elements (.Array t n) t
  | vector {t} : Elements (.Vec t) t
  | slice {t} : Elements (.Slice t) t

inductive Projects (types : Table) : Schema.Ty → List Proj → Schema.Ty → Prop
  | here {t} : Projects types t [] t
  | field {id d i f ps t} : types[id]? = some (.Struct d) → d.fields[i]? = some f →
      Projects types f.ty ps t → Projects types (.Struct id) (.field i :: ps) t
  | index {seq elem slot ps t} : Elements seq elem → Projects types elem ps t →
      Projects types seq (.index slot :: ps) t
  | range {seq elem a b} : Elements seq elem →
      Projects types seq [.range a b] (.Slice elem)

inductive Formal : Bool → Schema.Ty → Schema.Ty → Prop
  | direct {t} : Formal false t t
  | slice {seq elem} : Elements seq elem → Formal true seq (.Slice elem)

variable {types : Table} {seq elem t u : Schema.Ty} {c : Option Nat}
  {xs ys : List Value} {ps : List Proj} {s : Frame} {x v r y : Value}
  {p : Path} {i j : Nat} {flag : Bool}

theorem Typed.sequence (form : Elements seq elem) (ok : Typed types seq (pack c xs)) :
    (∀ x ∈ xs, Typed types elem x) ∧
    (∀ ys : List Value, ys.length = xs.length → (∀ y ∈ ys, Typed types elem y) →
      Typed types seq (pack c ys)) := by
  cases form <;> cases c <;> cases ok
  · rename_i all len
    exact ⟨all,fun _ size each => .array (size.trans len) each⟩
  · rename_i all bound
    exact ⟨all,fun _ size each => .vector (size.symm ▸ bound) each⟩
  · rename_i all
    exact ⟨all,fun _ _ each => .slice each⟩

private theorem record_step {id : Nat} {d : Schema.StructDef} {f : Schema.FieldDef}
    (decl : types[id]? = some (.Struct d)) (field : d.fields[i]? = some f)
    (ok : Typed types (.Struct id) (.record id xs)) (got : xs[i]? = some v) :
    Typed types f.ty v ∧
    ∀ y, Typed types f.ty y → Typed types (.Struct id) (.record id (xs.set i y)) := by
  cases ok with
  | record layout len each =>
    cases decl.symm.trans layout
    refine ⟨each i f field v got,fun y typed => .record decl (by simpa using len) ?_⟩
    intro j g other w src
    by_cases same : i = j
    · subst j
      cases field.symm.trans other
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp got).1] at src
      cases src; exact typed
    · rw [List.getElem?_set_ne same] at src
      exact each _ _ other w src

private theorem set_typed (all : ∀ x ∈ xs, Typed types t x) (typed : Typed types t y) :
    ∀ x ∈ xs.set i y, Typed types t x := by
  intro x mem
  obtain ⟨j,h⟩ := List.mem_iff_getElem?.mp mem
  by_cases eq : i = j
  · subst j
    have lt := (List.getElem?_eq_some_iff.mp h).1
    rw [List.length_set] at lt
    rw [List.getElem?_set_self lt] at h
    cases h; exact typed
  rw [List.getElem?_set_ne eq] at h
  exact all _ (List.mem_of_getElem? h)

theorem Projects.image (proj : Projects types t ps u) (linked : Linked s ps p)
    (found : At p r x) (ok : Typed types t r) :
    Typed types u x ∧ ∀ y, p.Width y → Typed types u y → Typed types t (p.put r y) := by
  induction proj generalizing p r with
  | here =>
    cases linked
    cases found
    exact ⟨ok,fun _ _ typed => typed⟩
  | @field recordId _ _ _ _ _ decl field _ ih =>
    cases linked with
    | @field _ id _ q below =>
      obtain ⟨vs,rfl,v,seen,child⟩ := found.extractChild
      change Typed types _ (.record id vs) at ok
      have same : recordId = id := by cases ok; rfl
      subst id
      obtain ⟨typed,replace⟩ := record_step decl field ok seen
      obtain ⟨leaf,next⟩ := ih below child typed
      refine ⟨leaf,?_⟩
      intro y width yes
      rw [child_put seen]
      exact replace _ (next y width yes)
  | index shape _ ih =>
    cases linked with
    | index _ below =>
      obtain ⟨vs,rfl,v,seen,child⟩ := found.extractChild
      obtain ⟨typed,replace⟩ := Typed.sequence shape ok
      obtain ⟨leaf,next⟩ := ih below child (typed v (List.mem_of_getElem? seen))
      refine ⟨leaf,?_⟩
      intro y width yes
      rw [child_put seen]
      exact replace _ (by simp) (set_typed typed (next y width yes))
  | range shape =>
    cases linked with
    | range =>
      obtain ⟨vs,rfl,ord,hi,rfl⟩ := found.slice
      obtain ⟨typed,replace⟩ := Typed.sequence shape ok
      refine ⟨.slice fun x mem => typed x (List.mem_of_mem_drop (List.mem_of_mem_take mem)),?_⟩
      rintro y ⟨ys,rfl,len⟩ yes
      cases yes with
      | slice all =>
        rw [window_put]
        apply replace _ (splice_frame ord hi len).1
        intro v mem
        rcases List.mem_append.mp mem with front | tail
        · rcases List.mem_append.mp front with first | second
          · exact typed _ (List.mem_of_mem_take first)
          · exact all _ second
        · exact typed _ (List.mem_of_mem_drop tail)

theorem Formal.input (mode : Formal flag t u) (ok : Typed types t v)
    (exposed : Exposes flag v x) : Typed types u x := by
  cases mode with
  | direct => cases exposed; exact ok
  | slice shape => cases exposed; exact .slice (Typed.sequence shape ok).1

theorem Formal.output (mode : Formal flag t u) (ok : Typed types t v)
    (posted : Typed types u x) (conv : Repack flag v x y) : Typed types t y := by
  cases mode with
  | direct => cases conv; exact posted
  | slice shape =>
    cases conv with
    | slice len =>
      cases posted with
      | slice each => exact (Typed.sequence shape ok).2 _ len each

end Makoto.S1.Loans.Nested
