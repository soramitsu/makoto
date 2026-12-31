import HostTypedSpecInfer
import HostTypedStatsPost

/-! Inspect the exact clauses in each decoded executable body, with
    the checked special cases in the field refinement scan. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {m : Meaning} {r : Table} {t : Schema.Ty}
  {v : Value} {d : Image} {w : IntTy} {i j : Nat} {e a b : Spec} {view : View}
variable {γ : Scope} {f : Func} {args : List Value} {st : Store} {x y : Image}
    {sp : Span} {z : Binder}
variable {ids : List Nat} {code : Raw.Block} {bs : List UInt8} {c : Clause}

def regular (p : Schema.Program) (r : Table) (γ : Scope) (c : Clause) : Bool :=
  !Refinements.ordinary c.prop || (decide (c.prop.ty = .Bool) && infer p r 64 γ c.prop)

def body (p : Schema.Program) (r : Table) (ids : List Nat) (i : Nat) (f : Func) : Bool :=
  (decide (i ∉ ids) || (f.requires.isEmpty && f.ensures.isEmpty)) &&
    f.requires.all (regular p r (before f)) && f.ensures.all (regular p r (after f))

def scan (p : Schema.Program) (r : Table) (ids : List Nat) : Bool :=
  Refinements.scan p ids && p.fns.zipIdx.all fun (f,i) => f.body.isNone || body p r ids i f

def check (bs : List UInt8) (ids : List Nat) : Option (Schema.Program × Table) := do
  let (p,r) ← WindowsMeaning.check bs
  guard (scan p r ids)
  return (p,r)

theorem inspected (ok : check bs ids = some (p,r)) :
    WindowsMeaning.check bs = some (p,r) ∧ scan p r ids = true := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨⟨_,_⟩,found,_,used,eq⟩ := ok
  cases eq
  exact ⟨found,used⟩

theorem atBody (ok : scan p r ids = true) (idx : p.fns[i]? = some f)
    (has : f.body = some code) :
    Refinements.body p ids i f = true ∧ body p r ids i f = true := by
  have both := Bool.and_eq_true_iff.mp ok
  have hit := List.all_eq_true.mp both.2 (f,i) (List.mem_zipIdx_iff_getElem?.mpr idx)
  exact ⟨Refinements.atBody both.1 idx has,by simpa only [has,Option.isNone_some,Bool.false_or] using hit⟩

theorem entry (ok : regular p r γ c = true) (plain : Refinements.ordinary c.prop = true) :
    c.prop.ty = .Bool ∧ infer p r 64 γ c.prop = true := by
  simpa only [regular,plain,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] using ok

#print axioms inspected
#print axioms atBody
#print axioms entry
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications
