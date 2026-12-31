import HostProjectedFieldsCoercion

/-! Use the caller inputs for a precondition. On return, a
    mutable argument denotes the final slot and Old still denotes the
    caller input. The dedicated result form reads the returned record. -/
namespace Makoto.S1.HostReserve.Projected.Fields
open Schema Raw Full
open Goal.WindowsMeaning Goal.WindowsMeaning.Specifications
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {u : Goal.View} {γ : Scope}
    {e x y : Spec} {ty : Schema.Ty} {sp : Schema.Span} {i j : Nat} {w : IntTy}
    {c : Clause} {m : Goal.Meaning} {v : Full.Value} {t : Store}
    {args : List Full.Value} {r s : Int} {ids : List Nat}

open EchoLock

def clauses (p : Schema.Program) (f : Func) :=
  ((f.requires ++ f.ensures).all (fun c => Refinements.ordinary c.prop) ||
    decide (StatsRefinement.recognize p 2 = some layout)) &&
  f.requires.all (fun c => inspect p (before f) (expose c.prop)) &&
  f.ensures.all (fun c => inspect p (after f) (expose c.prop))

theorem recognized (ok : clauses p f = true) (mem : c ∈ f.requires ++ f.ensures)
    (special : Refinements.ordinary c.prop ≠ true) :
    StatsRefinement.recognize p 2 = some layout := by
  have either := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  exact of_decide_eq_true ((Bool.or_eq_true_iff.mp either).resolve_left
    fun all => special (List.all_eq_true.mp all c mem))

variable [m : Goal.Meaning]

def Proper (p : Schema.Program) (u : Goal.View) (cs : List Clause) :=
  ∀ c ∈ cs, Reads p u (expose c.prop) ∧ (Goal.mean p u (expose c.prop)).yes

theorem atEntry (ok : clauses p f = true) (body : Refinements.body p ids i f = true)
    (idx : p.fns[i]? = some f) (good : Static.Admissible p f args)
    (pre : Refinements.Precondition m p f args) :
    Proper p (Bounds.before args) f.requires := by
  intro c mem
  have checkedAll := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  refine ⟨checked (List.all_eq_true.mp checkedAll c mem) (initial good),?_⟩
  by_cases plain : Refinements.ordinary c.prop = true
  · unfold expose
    rw [if_pos plain]
    exact (Refinements.pre pre).2 c mem
  have decl := recognized ok (List.mem_append_left _ mem) plain
  obtain ⟨v,found,_,valid,_⟩ := Refinements.incoming body idx good pre c mem
    (Bool.eq_false_iff.mpr plain)
  have hit := List.all_eq_true.mp (Bool.and_eq_true_iff.mp body).1 c mem
  have use := (Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp hit).resolve_left plain)).2
  exact ordered decl valid plain (.inl ⟨use,by simp [Bounds.before,Goal.inputs,found]⟩)

theorem atReturn (ok : clauses p f = true) (good : Static.Admissible p f args)
    (st : Ensure.State p f args t v) (post : Refinements.Postcondition m p f args t v) :
    Proper p (Ensure.view f args t v) f.ensures := by
  have loans : Execution.Loans p f t :=
    fun j loan d row => st.complete j d (Goal.exclusiveMem.mpr loan) row
  intro c mem
  have fit := finalView good loans st.typed
  refine ⟨checked (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 c mem) fit,?_⟩
  have assertion := post c mem
  split at assertion
  · rename_i plain
    unfold expose
    rw [if_pos plain]
    exact assertion
  rename_i special
  have decl := recognized ok (List.mem_append_right _ mem) special
  rcases assertion with ⟨condition,exclusive,valid,_⟩|⟨condition,valid,_⟩
  · exact ordered decl valid special (.inl ⟨condition,by simp [Ensure.view,Goal.finals,exclusive]⟩)
  exact ordered decl valid special (.inr ⟨condition,rfl⟩)

#print axioms recognized
#print axioms atEntry
#print axioms atReturn
end Makoto.S1.HostReserve.Projected.Fields
