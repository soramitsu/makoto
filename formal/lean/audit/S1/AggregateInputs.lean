import AggregateCoverage

/-! Show each source precondition has an inhabitant. Certification checks
    the dependency structure of the types. No sample value or concrete
    execution is needed for the universal safety proof. -/
namespace Makoto.S1.Aggregate
open Loans Loans.Nested Loans.Nested.Borrow
set_option autoImplicit false
set_option maxHeartbeats 5000000

def possible (ts : Table) : Nat → Schema.Ty → Bool
  | 0,_ => false
  | _+1,.Int .U8 | _+1,.Array (.Int .U8) _ => true
  | n+1,.Struct i =>
    match ts[i]? with
    | some (.Struct d) => d.fields.all (fun f => possible ts n f.ty)
    | _ => false
  | _,_ => false

def initialized (p : Schema.Program) (i : Nat) :=
  if i < 5 then true else
  (p.fns[i]?).any fun (f : Schema.Func) =>
    (params f).all fun j => (localTy f.locals j).any (possible p.types (p.types.length+1))

def inhabited (p : Schema.Program) :=
  (List.range p.fns.length).all (initialized p)

variable {p : Schema.Program} {f : Schema.Func} {ts : Table} {n i : Nat} {ty : Schema.Ty}

private theorem fields (fs : List Schema.FieldDef)
    (ok : ∀ f ∈ fs, ∃ x, Typed ts f.ty x) :
    ∃ xs : List Value, xs.length = fs.length ∧
      ∀ (i : Nat) (f : Schema.FieldDef), fs[i]? = some f → ∀ x, xs[i]? = some x → Typed ts f.ty x := by
  induction fs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons f fs ih =>
    obtain ⟨x,typed⟩ := ok f List.mem_cons_self
    obtain ⟨xs,len,good⟩ := ih (fun a mem => ok a (List.mem_cons_of_mem _ mem))
    refine ⟨x::xs,by simp [len],?_⟩
    intro i field found v seen
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at found seen
      cases found
      cases seen
      exact typed
    | succ i => exact good i _ found _ seen

private theorem value (ok : possible ts n ty = true) : ∃ x, Typed ts ty x := by
  have zero : Typed ts (.Int .U8) (.num (Mixed.machine .U8) 0) := .int (by decide)
  induction n generalizing ty with
  | zero => contradiction
  | succ n ih =>
    unfold possible at ok
    split at ok <;> try contradiction
    · exact ⟨_,zero⟩
    · rename_i k eq
      refine ⟨.array (List.replicate k (.num (Mixed.machine .U8) 0)),
        .array (List.length_replicate ..) ?_⟩
      intro x mem
      rw [(List.mem_replicate.mp mem).2]
      exact zero
    · rename_i i eq
      cases eq
      split at ok <;> try contradiction
      rename_i d found
      obtain ⟨xs,len,good⟩ := fields d.fields fun a mem => ih (List.all_eq_true.mp ok a mem)
      exact ⟨_,.record found len good⟩

theorem witness (ok : inhabited p = true) (ge : 5 ≤ i) (found : p.fns[i]? = some f) :
    ∃ s, Input p f s := by
  classical
  have bound := (List.getElem?_eq_some_iff.mp found).choose
  have pass := List.all_eq_true.mp ok i (List.mem_range.mpr bound)
  rw [initialized,if_neg (Nat.not_lt.mpr ge),found] at pass
  have every : ∀ j, ∃ x, j ∈ params f → ∀ ty, localTy f.locals j = some ty → Typed p.types ty x := by
    intro j
    by_cases mem : j ∈ params f
    · have yes : (localTy f.locals j).any (possible p.types (p.types.length+1)) = true :=
        List.all_eq_true.mp (show (params f).all _ = true from pass) j mem
      cases eq : localTy f.locals j with
      | none => rw [eq] at yes; contradiction
      | some ty =>
        rw [eq] at yes
        obtain ⟨x,h⟩ := value (ts := p.types) (n := p.types.length+1) (ty := ty) yes
        exact ⟨x,fun _ _ t => by cases t; exact h⟩
    · exact ⟨.unit,fun h => False.elim (mem h)⟩
  let s : Frame := fun j => if j ∈ params f then some (every j).choose else none
  refine ⟨s,?_,?_,?_⟩
  · intro j ty x t present
    unfold s at present
    split at present <;> try contradiction
    rename_i jmem
    cases present
    exact (every j).choose_spec jmem ty t
  · intro j mem
    exact ⟨_,if_pos mem⟩
  · exact fun j out => if_neg out

#print axioms witness
end Makoto.S1.Aggregate
