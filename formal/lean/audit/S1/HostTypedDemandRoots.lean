import HostTypedDemandInitial

/-! End-to-end recursive entry, preservation and termination from the
    original executable clauses. There is no assumption of argument
    readiness, of a separate recursive certificate or of final types. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed.Roots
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

open HostLive
variable {obs : Machine.Obs} {req : HostBox.Request obs}
    {answer : Answer Raw.Window (HostBox.Memory obs) Value}

def Chain (p : Schema.Program) (m : Meaning) (i : Nat) (g : SpecFn) (ds : List Image) :=
  Ready p i g ds ∧ Application p m i ds ∧
  (∀ n next, Reached p m i g ds n next →
    Ready p i g next ∧ rank next + n ≤ rank ds ∧ Application p m i next) ∧
  ∃ n last, Reached p m i g ds n last ∧ n ≤ rank ds ∧
    edges p m (.given g last) i g.body = some []

def Entries (p : Schema.Program) (m : Meaning) (v : View) (e : Spec) :=
  ∃ refs, listed e = some refs ∧ sites e = some (refs.map Prod.fst) ∧
    ∀ i es, (i,es) ∈ refs → ∀ g, p.specFns[i]? = some g → g.recursive = true →
      Chain p m i g (@means m p v es)

def Starts (p : Schema.Program) (m : Meaning) (v : View) (e : Spec) :=
  ∀ bound, Entries p m {v with bound} e ∧ Entries p m {v with cur := v.old, bound} e

theorem opened (ok : check bs ids = some (p,r)) (idx : p.fns[caller]? = some f)
    (has : f.body = some code) (mem : c ∈ f.requires ++ f.ensures)
    (good : Static.Admissible p f args) (pre : Refinements.Precondition m p f args)
    (frame : Frame p f args v) : Entries p m v c.prop := by
  obtain ⟨refs,found,labels,_⟩ := complete ok idx has mem
  refine ⟨refs,found,labels,?_⟩
  intro i es member g decl live
  have typed := (inspected ok).1
  have first := entrance ok idx has mem found member decl live good pre frame
  exact ⟨first,definitions (Typed.inspected typed).1 first.2.2,
    fun _ _ path => preserved typed live first path,terminates typed live first⟩

theorem starts (ok : check bs ids = some (p,r)) (idx : p.fns[caller]? = some f)
    (has : f.body = some code) (mem : c ∈ f.requires ++ f.ensures)
    (good : Static.Admissible p f args) (pre : Refinements.Precondition m p f args)
    (frame : Frame p f args v) : Starts p m v c.prop := by
  intro env
  have fresh : Frame p f args {v with bound := env} :=
    ⟨frame.old,frame.fixed,frame.now,frame.saved⟩
  exact ⟨opened ok idx has mem good pre fresh,opened ok idx has mem good pre (snapshot fresh)⟩

theorem precondition (ok : check bs ids = some (p,r)) (idx : p.fns[caller]? = some f)
    (has : f.body = some code) (good : Static.Admissible p f args)
    (pre : Refinements.Precondition m p f args) (mem : c ∈ f.requires) :
    Starts p m (Bounds.before args) c.prop :=
  starts ok idx has (List.mem_append.mpr (.inl mem)) good pre (before good pre.1)

theorem postcondition (ok : check bs ids = some (p,r)) (idx : p.fns[req.fid]? = some f)
    (has : f.body = some code) (good : Static.Admissible p f req.args)
    (pre : Refinements.Precondition m p f req.args)
    (run : HostReserve.enter p req = .success answer) (mem : c ∈ f.ensures) :
    Starts p m (Bounds.after f req.args answer.memory.host.calls.live.store answer.value)
      c.prop := by
  have typed := (inspected ok).1
  have demand := (Typed.inspected typed).1
  have checked := (Demands.inspected demand).1
  have lengths := (Bounds.inspected checked).2.2.1
  have loans := Execution.recovered idx run
  have spans := StaticFlow.LoanLengths.spans lengths idx has good run
  exact starts ok idx has (List.mem_append.mpr (.inr mem)) good pre (after good pre.1 loans spans)

#print axioms opened
#print axioms starts
#print axioms precondition
#print axioms postcondition
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed.Roots
