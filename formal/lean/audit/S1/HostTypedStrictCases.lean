import HostTypedStrictDomain

/-! Obtain the strict argument and result statements at the entry
    snapshot and after a successful call. Actual call terms and the
    sequence of target identifiers come from the decoded clauses. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed.Strict
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {r : Table} {m : Meaning} {f : Func} {v : View}
    {e a b : Spec} {z : Binder} {i j : Nat} {x y : Int} {g : SpecFn}
    {ds : List Image} {xs : List Int} {c : Clause}
variable {t : Schema.Ty} {w : IntTy} {d : Image} {bs : List UInt8} {ids : List Nat}
variable {args : List Value} {out : Value} {store : Store}
  {es : List Spec} {code : Raw.Block} {caller : Nat}
variable {sp : Span} {refs : Roots.References}

open HostLive
variable {obs : Machine.Obs} {req : HostBox.Request obs}
    {answer : Answer Raw.Window (HostBox.Memory obs) Value}

def Checked (p : Schema.Program) (r : Table) (v : View) (e : Spec) :=
  ∃ labels, inventory e = some labels ∧ sites e = some (labels.map Site.id) ∧
    ∀ s ∈ labels, Live p r v s

def Complete (p : Schema.Program) (r : Table) (v : View) (e : Spec) :=
  ∀ bound, Checked p r {v with bound} e ∧ Checked p r {v with cur := v.old, bound} e

theorem verified (ok : check bs ids = some (p,r)) (idx : p.fns[caller]? = some f)
    (has : f.body = some code) (mem : c ∈ f.requires ++ f.ensures)
    (good : Static.Admissible p f args)
    (pre : Refinements.Precondition (interpretation p r) p f args)
    (frame : Roots.Frame p f args v) : Checked p r v c.prop := by
  have hit := List.all_eq_true.mp (inspected ok).2 f (List.mem_of_getElem? idx)
  simp only [has,Option.isNone_some,Bool.false_or] at hit
  obtain ⟨labels,found,both⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp hit c mem)
  have pair := Bool.and_eq_true_iff.mp both
  exact ⟨labels,found,of_decide_eq_true pair.1,fun _ member =>
    live ok good pre frame (List.all_eq_true.mp pair.2 _ member)⟩

theorem complete (ok : check bs ids = some (p,r)) (idx : p.fns[caller]? = some f)
    (has : f.body = some code) (mem : c ∈ f.requires ++ f.ensures)
    (good : Static.Admissible p f args)
    (pre : Refinements.Precondition (interpretation p r) p f args)
    (frame : Roots.Frame p f args v) : Complete p r v c.prop := by
  intro env
  have fresh : Roots.Frame p f args {v with bound := env} :=
    ⟨frame.old,frame.fixed,frame.now,frame.saved⟩
  exact ⟨verified ok idx has mem good pre fresh,verified ok idx has mem good pre (Roots.snapshot fresh)⟩

theorem precondition (ok : check bs ids = some (p,r)) (idx : p.fns[caller]? = some f)
    (has : f.body = some code) (good : Static.Admissible p f args)
    (pre : Refinements.Precondition (interpretation p r) p f args) (mem : c ∈ f.requires) :
    Complete p r (Bounds.before args) c.prop :=
  complete ok idx has (List.mem_append.mpr (.inl mem)) good pre (Roots.before good pre.1)

theorem postcondition (ok : check bs ids = some (p,r)) (idx : p.fns[req.fid]? = some f)
    (has : f.body = some code) (good : Static.Admissible p f req.args)
    (pre : Refinements.Precondition (interpretation p r) p f req.args)
    (run : HostReserve.enter p req = .success answer) (mem : c ∈ f.ensures) :
    Complete p r (Bounds.after f req.args answer.memory.host.calls.live.store answer.value)
      c.prop := by
  have typed := (Roots.inspected (inspected ok).1).1
  have demand := (Typed.inspected typed).1
  have checked := (Demands.inspected demand).1
  have lengths := (Bounds.inspected checked).2.2.1
  have loans := Execution.recovered idx run
  have spans := StaticFlow.LoanLengths.spans lengths idx has good run
  exact complete ok idx has (List.mem_append.mpr (.inr mem)) good pre
    (Roots.after good pre.1 loans spans)

#print axioms verified
#print axioms complete
#print axioms precondition
#print axioms postcondition
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed.Strict
