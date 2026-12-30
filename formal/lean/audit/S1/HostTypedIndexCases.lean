import HostTypedIndexBasis
import HostTypedSpans

/-! The index check is tied to the same decoded body, argument list,
    completed host call and checked postconditions. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {q : Quantities} {g h : List Fact} {s t u : Expr} {k : Int} {i : Nat}
variable {p : Schema.Program} {r : Table} {m : Meaning} {f : Func} {v : View}
    {e a b : Spec} {z : Binder} {σ : Names} {post : Bool} {j : Nat}
variable {args : List Value} {out : Value} {store : Store} {d : Image}
    {ty : Schema.Ty} {c : Clause} {ids : List Nat} {code : Raw.Block}

open HostLive
variable {bs : List UInt8} {obs : Machine.Obs} {req : HostBox.Request obs}
    {answer : Answer Raw.Window (HostBox.Memory obs) Value}

def body (p : Schema.Program) (r : Table) (f : Func) : Bool :=
  f.requires.all (fun c => inspect p r f false (entryFacts p r f) 64 emptyNames [] c.prop) &&
  f.ensures.all (fun c => inspect p r f true (exitFacts p r f) 64 emptyNames [] c.prop)

def scan (p : Schema.Program) (r : Table) : Bool :=
  StaticFlow.LoanLengths.scan p && p.fns.all (fun f => f.body.isNone || body p r f)

def check (bs : List UInt8) (ids : List Nat) : Option (Schema.Program × Table) := do
  let (p,r) ← Specifications.check bs ids
  guard (scan p r)
  return (p,r)

theorem inspected (ok : check bs ids = some (p,r)) :
    Specifications.check bs ids = some (p,r) ∧ accepts p r = true ∧
    StaticFlow.LoanLengths.scan p = true ∧ ∀ (i : Nat) (f : Func), p.fns[i]? = some f →
      ∀ code, f.body = some code → body p r f = true := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨⟨_,_⟩,found,_,used,eq⟩ := ok
  cases eq
  have both := Bool.and_eq_true_iff.mp used
  refine ⟨found,(WindowsMeaning.inspected (Specifications.inspected found).1).2.1,both.1,?_⟩
  intro i f idx code has
  have hit := List.all_eq_true.mp both.2 f (List.mem_of_getElem? idx)
  simpa only [has,Option.isNone_some,Bool.false_or] using hit

theorem precondition (ok : check bs ids = some (p,r)) (idx : p.fns[i]? = some f)
    (has : f.body = some code) (good : Static.Admissible p f args)
    (pre : Refinements.Precondition (interpretation p r) p f args)
    (mem : c ∈ f.requires) :
    Safe p (interpretation p r) (before args) c.prop := by
  have info := inspected ok
  have all := (Bool.and_eq_true_iff.mp (info.2.2.2 _ _ idx _ has)).1
  have base := entryValid (d:=.unit) (slots:=fun _ => 0) info.2.1 good pre
  exact guardedPaths (i:=64) info.2.1 initial base vacuous (List.all_eq_true.mp all c mem)

theorem postcondition (ok : check bs ids = some (p,r)) (idx : p.fns[req.fid]? = some f)
    (has : f.body = some code) (good : Static.Admissible p f req.args)
    (pre : Refinements.Precondition (interpretation p r) p f req.args)
    (run : HostReserve.enter p req = .success answer)
    (promised : Refinements.Postcondition (interpretation p r) p f req.args
      answer.memory.host.calls.live.store answer.value)
    (mem : c ∈ f.ensures) :
    Safe p (interpretation p r) (after f req.args answer.memory.host.calls.live.store answer.value)
      c.prop := by
  have info := inspected ok
  have all := (Bool.and_eq_true_iff.mp (info.2.2.2 _ _ idx _ has)).2
  have loans := Execution.recovered idx run
  have spans := StaticFlow.LoanLengths.spans info.2.2.1 idx has good run
  have typed := Refinements.returnedType idx run
  have base := exitValid (slots:=fun _ => 0) info.2.1 good pre loans spans typed promised
  exact guardedPaths (i:=64) info.2.1 (returned good loans spans typed) base vacuous (List.all_eq_true.mp all c mem)

#print axioms inspected
#print axioms precondition
#print axioms postcondition
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
