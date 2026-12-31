import HostTypedExposedOrder
import HostTypedReadOrder

/-! Require a real read of every clause on the way to the first
    failure. No successful execution or prior satisfaction of the
    whole contract is needed to find this decision. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Exposed
open Schema HostLive EchoLock Goal.Package
open Specifications.Bounds
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5700000

variable {p : Schema.Program} {m : Meaning} {w : View} {v : Value}
    {e a b : Spec} {x y : Int} {j : Nat} {c : Clause} {s : Span}


variable {f : Func} {args : List Value} {i : Nat} {ids : List Nat}
    {cs : List Clause} {z : Image}

def Pass (p : Schema.Program) (m : Meaning) (w : View) (cs : List Clause) :=
  ∀ c ∈ cs, ReadsAs p m w (expression c.prop) (.bool true)

def Stop (p : Schema.Program) (m : Meaning) (w : View) (cs : List Clause) (i : Nat) (z : Image) :=
  ∃ left c right, cs = left ++ c :: right ∧ left.length = i ∧ Pass p m w left ∧
    ReadsAs p m w (expression c.prop) z ∧ z ≠ .bool true

def Next (p : Schema.Program) (m : Meaning) (w : View) (cs : List Clause) :=
  ∀ left c right, cs = left ++ c :: right → Pass p m w left →
    ∃ z, ReadsAs p m w (expression c.prop) z

theorem unchanged (ok : Refinements.ordinary e = true) : expression e = e := by
  unfold expression
  rw [if_pos ok]

theorem prior (passed : Pass p m w cs) : Passed p m w cs := by
  intro d mem _ plain
  have hit := passed d mem
  rw [unchanged plain] at hit
  exact (Specifications.Bounds.agrees hit).symm

theorem record (ok : Refinements.body p ids i f = true) (idx : p.fns[i]? = some f)
    (good : Static.Admissible p f args) (mem : c ∈ f.requires)
    (special : Refinements.ordinary c.prop ≠ true) :
    Counter.invariant layout 2 c.prop = true ∧
      ∃ a b, args[0]? = some (stats a b) ∧
        ReadsAs p m (before args) (expression c.prop) (.bool (decide (b ≤ a))) := by
  have hit := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 c mem
  simp only [Bool.or_eq_true,Bool.and_eq_true] at hit
  obtain ⟨access,shape⟩ := hit.resolve_left special
  obtain ⟨decl,loan,localTy⟩ := Refinements.exclusive access idx
  obtain ⟨d,atZero,ty⟩ := Option.map_eq_some_iff.mp localTy
  obtain ⟨param,has,_⟩ := (Option.any_eq_true ..).mp loan
  have size : 0 < args.length := by
    rw [good.count]
    exact (List.getElem?_eq_some_iff.mp has).choose
  have found := List.getElem?_eq_getElem size
  have typed := Static.fitsHas (good.typed _ _ _ found atZero)
  rw [ty] at typed
  obtain ⟨a,b,eq,_,_⟩ := (StatsRefinement.typed_iff decl).mp typed
  rw [eq] at found
  change args[0]? = some (stats a b) at found
  exact ⟨shape,a,b,found,localOrder shape special (by simp [before,inputs,found])
    (Refinements.reads shape a b)⟩

theorem ready (ok : Refinements.body p ids i f = true) (idx : p.fns[i]? = some f)
    (good : Static.Admissible p f args) (order : Ordered p m (before args) f.requires) :
    Next p m (before args) f.requires := by
  intro left c right split passed
  by_cases plain : Refinements.ordinary c.prop = true
  · rw [unchanged plain]
    exact ⟨_,order left c right split (prior passed)⟩
  have mem : c ∈ f.requires := by rw [split]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨_,_,_,_,hit⟩ := record (m := m) ok idx good mem plain
  exact ⟨_,hit⟩

#print axioms unchanged
#print axioms prior
#print axioms record
#print axioms ready
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Exposed
