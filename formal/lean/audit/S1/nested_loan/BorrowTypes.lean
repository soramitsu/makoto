import NestedLoanCall
import MixedTrace

/-! Infer the nominal source, leaf and formal types at every reference.
Only supported paths can succeed. A frame may omit uninitialised locals. -/
namespace Makoto.S1.Loans.Nested.Borrow
set_option maxHeartbeats 3000000

deriving instance DecidableEq for Schema.Ty

abbrev Slots := List Schema.LocalDecl

def Valid (types : Table) (ls : Slots) (s : Frame) :=
  ∀ i ty v, localTy ls i = some ty → s i = some v → Typed types ty v

def element : Schema.Ty → Option Schema.Ty
  | .Array t _ | .Vec t | .Slice t => some t
  | _ => none

def inferPath (types : Table) : List Proj → Schema.Ty → Option Schema.Ty
  | [],t => some t
  | .field i :: ps,.Struct id => do
    let .Struct d ← types[id]? | none
    let f ← d.fields[i]?
    inferPath types ps f.ty
  | .index _ :: ps,t => do inferPath types ps (← element t)
  | [.range _ _],t => return .Slice (← element t)
  | _,_ => none

def project (types : Table) (ls : Slots) (p : Place) : Option Schema.Ty := do
  inferPath types p.path (← localTy ls p.root)

def asFormal (flag : Bool) (t : Schema.Ty) : Option Schema.Ty :=
  if flag then (element t).map Schema.Ty.Slice else some t

def reference (g : Context) (l : Loan) : Bool :=
  match (project g.types g.caller l.place).bind (asFormal l.asSlice) with
  | none => false
  | some t => decide (localTy g.callee l.formal = some t)

variable {types : Table} {ls : Slots} {s t u : Frame} {x y z : Value}
  {a b : Schema.Ty} {ps : List Proj} {p : Place} {g : Context} {l : Loan}

theorem member (eq : element a = some b) : Elements a b := by
  cases a <;> cases eq
  · exact .array
  · exact .slice
  · exact .vector

theorem inferred (ok : inferPath types ps a = some b) : Projects types a ps b := by
  induction ps generalizing a with
  | nil => cases ok; exact .here
  | cons q ps ih =>
    cases q with
    | field i =>
      cases a <;> try contradiction
      rw [inferPath] at ok
      obtain ⟨d,lookup,rest⟩ := Option.bind_eq_some_iff.mp ok
      cases d <;> try contradiction
      obtain ⟨f,field,sub⟩ := Option.bind_eq_some_iff.mp rest
      exact .field lookup field (ih sub)
    | index =>
      rw [inferPath] at ok
      obtain ⟨_,ty,rest⟩ := Option.bind_eq_some_iff.mp ok
      exact .index (member ty) (ih rest)
    | range =>
      cases ps with
      | cons => contradiction
      | nil =>
        rw [inferPath] at ok
        obtain ⟨_,ty,eq⟩ := Option.bind_eq_some_iff.mp ok
        cases eq
        exact .range (member ty)
    | deref | variant => contradiction

theorem supported (ok : Projects types a ps b) : Supported ps := by
  induction ok with
  | here => exact .here
  | field _ _ _ ih => exact .field ih
  | index _ _ ih => exact .index ih
  | range => exact .range

theorem projected (ok : project types ls p = some b) :
    ∃ a, localTy ls p.root = some a ∧ Projects types a p.path b := by
  obtain ⟨_,slot,path⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨_,slot,inferred path⟩

theorem checkedRef (ok : reference g l = true) : g.ref l := by
  unfold reference at ok
  split at ok
  · contradiction
  rename_i ty found
  obtain ⟨_,proj,form⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_,root,path⟩ := projected proj
  refine ⟨_,_,_,root,path,?_,of_decide_eq_true ok⟩
  unfold asFormal at form
  cases e : l.asSlice with
  | false =>
    simp only [e,Bool.false_eq_true,if_false,Option.some.injEq] at form
    cases form
    exact .direct
  | true =>
    rw [e,if_pos rfl] at form
    obtain ⟨_,elem,rfl⟩ := Option.map_eq_some_iff.mp form
    exact .slice (member elem)

private theorem all_read {xs : List Value}
    (ok : ∀ x ∈ xs, x.allowed .read = true) : allowedAll .read xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [allowedAll,ok _ List.mem_cons_self,ih (fun y h => ok _ (List.mem_cons_of_mem _ h))]
    rfl

theorem readable (ok : Typed types a x) : x.allowed .read = true := by
  induction ok with
  | unit | bool | int => rfl
  | @record id d xs decl len _ ih =>
    apply all_read
    intro y h
    obtain ⟨i,atY⟩ := List.mem_iff_getElem?.mp h
    have lt := (List.getElem?_eq_some_iff.mp atY).1
    rw [len] at lt
    exact ih i _ (List.getElem?_eq_getElem lt) y atY
  | array _ _ ih | slice _ ih => exact all_read ih
  | vector cap _ ih =>
    simp [Value.allowed,cap,all_read ih]
    rfl

theorem viewTyped {v : View} (valid : Valid types ls s) (ok : project types ls p = some b)
    (found : view s p = some v) : Typed types b v.value := by
  obtain ⟨_,root,path⟩ := projected ok
  obtain ⟨_,slot,down⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_,link,atV⟩ := (supported path).resolve down
  exact (path.image link atV (valid _ _ _ root slot)).1

def widthOK : Value → Value → Bool
  | .array xs, .array ys => ys.length == xs.length
  | .array _, _ => false
  | _, _ => true

theorem sized (ok : widthOK x y = true) : SameSize x y := by
  rintro xs rfl
  cases y <;> try contradiction
  exact ⟨_,rfl,beq_iff_eq.mp ok⟩

theorem unchanged : SameSize x x := fun _ h => ⟨_,h,rfl⟩

theorem sizes (a : SameSize x y) (b : SameSize y z) : SameSize x z := by
  intro xs eq
  obtain ⟨ys,yEq,ly⟩ := a xs eq
  obtain ⟨zs,zEq,lz⟩ := b ys yEq
  exact ⟨_,zEq,lz.trans ly⟩

theorem whole {q : Path} {r : Value} (found : At q r x) (ok : SameSize x y) :
    SameSize r (q.put r y) := by
  cases found with
  | here => exact ok
  | @child xs k i p v _ hit sub =>
    rw [child_put hit]
    intro us eq
    cases k with
    | fields => contradiction
    | seq c =>
      cases c with
      | some => contradiction
      | none =>
        cases eq
        exact ⟨_,rfl,List.length_set⟩
  | @window xs c lo hi ord bound =>
    obtain ⟨ys,rfl,len⟩ := ok _ rfl
    rw [window_put]
    intro us eq
    cases c with
    | some => contradiction
    | none =>
      cases eq
      refine ⟨_,rfl,?_⟩
      simp only [List.length_append,List.length_take,List.length_drop] at *
      omega

end Makoto.S1.Loans.Nested.Borrow
