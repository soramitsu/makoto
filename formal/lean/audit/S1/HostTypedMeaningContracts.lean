import HostTypedMeaningPortPost
import HostTypedMeaningVisitPost

/-! Validate the calls in preconditions and postconditions on the
    decoded executable functions. A task may return with an arbitrary
    final store, so its promises must transfer without a loan hypothesis.
    Acyclic tables already have an unrestricted interpretation. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Execution
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

def special (p : Schema.Program) (f : Func) (e : Spec) : Table → Bool
  | .sum => conservation p f e
  | .service => parser p f e
  | .total => totals p f e
  | .acyclic => false

def body (p : Schema.Program) (r : Table) (ids : List Nat) (i : Nat) (f : Func) : Bool :=
  f.requires.all (fun c => neutral c.prop) &&
  f.ensures.all (fun c => neutral c.prop || (decide (i ∉ ids) && special p f c.prop r))

def scan (p : Schema.Program) (r : Table) (ids : List Nat) : Bool :=
  decide (r = .acyclic) || p.fns.zipIdx.all fun (f,i) =>
    f.body.isNone || body p r ids i f

def check (bs : List UInt8) (ids : List Nat) : Option (Schema.Program × Table) := do
  let (p,r) ← WindowsMeaning.check bs
  guard (scan p r ids)
  return (p,r)

variable {p : Schema.Program} {f : Func} {m : Meaning} {r : Table}
  {args : List Value} {t : Store} {v : Value} {e : Spec}
variable {i : Nat} {ids : List Nat} {code : Raw.Block} {bs : List UInt8}

theorem inspected (ok : check bs ids = some (p,r)) :
    WindowsMeaning.check bs = some (p,r) ∧ scan p r ids = true := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Static.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,read,_,pass,rfl,rfl⟩ := ok
  exact ⟨read,pass⟩

theorem atBody (ok : scan p r ids = true) (recursion : r ≠ .acyclic)
    (idx : p.fns[i]? = some f) (has : f.body = some code) :
    body p r ids i f = true := by
  have all := (Bool.or_eq_true_iff.mp ok).resolve_left
    (fun same => recursion (of_decide_eq_true same))
  have hit := List.all_eq_true.mp all (f,i) (List.mem_zipIdx_iff_getElem?.mpr idx)
  simpa only [has,Option.isNone_some,Bool.false_or] using hit

theorem requires (ok : body p r ids i f = true) (n m : Meaning)
    (needs : @Requires n p f args) : @Requires m p f args := by
  refine ⟨needs.1,fun c mem => ?_⟩
  rw [constant p m n c.prop (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 c mem)]
  exact needs.2 c mem

theorem post (defs : accepts p r = true) (law : Follows p m)
    (ok : body p r ids i f = true) (good : Static.Admissible p f args)
    (needs : @Requires m p f args) (restored : i ∉ ids → Loans p f t)
    (done : @Promises m p f args t v) : @Promises (interpretation p r) p f args t v := by
  intro c mem
  have compare : Compared p m r f args t v c.prop := by
    have hit := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 c mem
    rcases Bool.or_eq_true_iff.mp hit with plain | matched
    · exact constant p _ _ _ plain _
    obtain ⟨alone,test⟩ := Bool.and_eq_true_iff.mp matched
    cases r with
    | acyclic => contradiction
    | sum => exact conserved defs law good (restored (of_decide_eq_true alone)) test
    | service => exact parsed defs law good test
    | total => exact visited defs law good needs test
  change @mean m _ _ _ = @mean (interpretation p _) _ _ _ at compare
  rw [← compare]
  exact done c mem

#print axioms inspected
#print axioms atBody
#print axioms requires
#print axioms post
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Execution
