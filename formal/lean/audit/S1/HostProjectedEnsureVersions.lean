import HostProjectedEnsureSlice

/-! At each mutable argument the generator introduces a fresh name,
    indexed after the return binder. Track exactly which slots have yet
    to receive those names. -/
namespace Makoto.S1.HostReserve.Projected.Ensure
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {t : Store} {v : Full.Value} {args : List Full.Value}
    {σ τ μ δ : Goal.Sym} {ρ : Goal.Valuation} {gs hs : List Goal.Obligation} {n i : Nat}
    {entry : List (Option Goal.Term)} {out : Option Goal.Term} {cs : List Clause}
    {b : Goal.Var} {ws : List Goal.Term} {qs : List (Param × Nat)}

theorem extendsNames (ok : Goal.contract.anyLast p f qs n σ = some τ) :
    ∃ more, τ.binders = σ.binders ++ more := by
  induction qs generalizing n σ with
  | nil => cases ok; exact ⟨[],(List.append_nil _).symm⟩
  | cons x qs ih =>
    obtain ⟨q,j⟩ := x
    rw [Goal.contract.anyLast] at ok
    split at ok
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,_,_,ok⟩ := ok
      obtain ⟨rest,eq⟩ := ih ok
      rw [eq,List.append_assoc]
      exact ⟨_,rfl⟩
    exact ih ok

variable [Goal.Meaning]

def Current (p : Schema.Program) (f : Func) (args : List Full.Value) (t : Store)
    (ρ : Goal.Valuation) (qs : List (Param × Nat)) (cur : List (Option Goal.Term)) :=
  ∀ i (term : Goal.Term), cur[i]? = some (some term) →
    (∀ q, (q,i) ∈ qs → q.mode ≠ .RefMut) →
    term.val p ρ = Goal.finals f (Goal.inputs args) t i

theorem before (read : Initial p ρ entry args) :
    Current p f args t ρ f.params.zipIdx entry := by
  intro i term found known
  have no : Goal.exclusive f i = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    simp only [Goal.exclusive,Option.any_eq_true,decide_eq_true_eq] at yes
    obtain ⟨q,hit,exclusive⟩ := yes
    exact known q (List.mem_zipIdx_iff_getElem?.mpr hit) exclusive
  simpa [Goal.finals,no] using read i term found

theorem updated {q : Param} {d : LocalDecl}
    (ok : Current p f args t ρ ((q,i)::qs) entry)
    (exclusive : Goal.exclusive f i = true)
    (name : ρ (.free n d.ty) = Goal.image (Goal.slot t i)) :
    Current p f args t ρ qs (entry.set i (some (.var (.free n d.ty)))) := by
  intro j term found known
  rw [List.getElem?_set] at found
  split at found
  · rename_i eq
    subst j
    split at found <;> try contradiction
    cases found
    rw [Goal.Term.valVar,Goal.finals,if_pos exclusive,name]
  rename_i ne
  apply ok _ _ found
  intro a mem
  rcases List.mem_cons.mp mem with eq|inside
  · exact (ne (congrArg Prod.snd eq.symm)).elim
  exact known a inside

theorem lengths {xs : List Goal.Var}
    (left : Edge.Satisfied p ρ (Goal.lengths entry [b]))
    (right : Edge.Satisfied p ρ (Goal.lengths entry xs)) :
    Edge.Satisfied p ρ (Goal.lengths entry (b::xs)) := by
  intro h mem
  simp only [Goal.lengths,List.append_nil] at mem left
  rcases List.mem_append.mp mem with a|a
  · exact left _ a
  exact right _ a

#print axioms extendsNames
#print axioms before
#print axioms updated
#print axioms lengths
end Makoto.S1.HostReserve.Projected.Ensure
