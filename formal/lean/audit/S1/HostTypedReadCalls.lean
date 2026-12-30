import HostTypedDemandPackage
import HostTypedReadTruth

/-! Interpret a call on the values delivered by the read relation.
    For each accepted declaration the guarded domain is inhabited.
    The unconditional pre-call result does not require an entry
    premise or a successful execution. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6300000
set_option maxRecDepth 8192

variable {p : Schema.Program} {r : Table} {m : Meaning} {v : View}
    {x y : Image} {a b e : Spec} {w : IntTy} {t : Schema.Ty} {sp : Span}

open Demands
variable {bs : List UInt8} {ids : List Nat} {i : Nat} {es : List Spec}

theorem actualCall (ok : Demands.check bs ids = some (p,r))
    (site : Admitted p m v ⟨.Call i es,t,sp⟩) (values : Spec → Image)
    (done : ∀ a ∈ es, ReadsAs p m v a (values a)) :
    Application p m i (es.map values) := by
  have actual := direct ok site
  rw [many] at actual
  have same : es.map values = es.map (@mean m p v) := List.map_congr_left fun a mem => agrees (done a mem)
  rwa [same]

def Uses (p : Schema.Program) (m : Meaning) : Prop :=
  (∀ (i : Nat) g, p.specFns[i]? = some g →
    ∃ ds, List.length ds = g.params.length ∧ Permit p i ds ∧ Application p m i ds) ∧
  (∀ i ds, Permit p i ds → Application p m i ds) ∧
  ∀ (i : Nat) f code, p.fns[i]? = some f → f.body = some code →
    (∀ args, ∀ c ∈ f.requires, Admitted p m (before args) c.prop) ∧
    ∀ args, Static.Admissible p f args → Refinements.Precondition m p f args →
      ∀ store out, ∀ c ∈ f.ensures, Admitted p m (after f args store out) c.prop

theorem uses (ok : Demands.check bs ids = some (p,r)) : Uses p (interpretation p r) := by
  refine ⟨fun _ _ idx => inhabited ok idx,fun _ _ site => definitions ok site,?_⟩
  intro i f code idx has
  exact ⟨fun _ _ mem => Demands.precondition ok idx has mem,
    fun _ good pre _ _ _ mem => Demands.postcondition ok idx has good pre mem⟩

#print axioms actualCall
#print axioms uses
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
