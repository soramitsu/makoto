import HostTypedStatsTypes

/-! Evaluate a coercion from the refined local by reading the numbered
    fields of the actual object. The public check on field indices and
    types is separate from this evaluator, just as for constructor
    results. Exhibit a representable pair that distinguishes the old
    default image from the checked field values. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Refinements
open Schema HostLive EchoLock
open Goal.Package
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {a : HostBox.Request obs}
    {out : Answer Raw.Window (HostBox.Memory obs) Value} {m : Meaning}

variable {e : Spec} {v : Value} {j : Nat} {w : View}

def field (v : Value) : Spec → Option Int
  | ⟨.Lift ⟨.Field ⟨.Coerce ⟨.Local 0,_,_⟩,_,_⟩ j,_,_⟩,_,_⟩ =>
    StatsConstructor.fieldAt v j
  | _ => none

def localRead (v : Value) : Spec → Option Bool
  | ⟨.Binary .Le a b,.Bool,_⟩ => do
    let x ← field v a
    let y ← field v b
    return decide (x ≤ y)
  | _ => none

theorem fieldAt (ok : Counter.throughBase layout 2 j e = true) :
    field v e = StatsConstructor.fieldAt v j ∧ ∀ m p (w : View), @mean m p w e = .unit := by
  unfold Counter.throughBase at ok
  split at ok <;> try contradiction
  simp only [decide_eq_true_eq] at ok
  obtain ⟨_,_,rfl,_⟩ := ok
  exact ⟨rfl,fun _ _ _ => by simp [mean,Image.unit]⟩

theorem oldClause (ok : Counter.invariant layout 2 e = true) :
    (@mean m p w e).yes := by
  unfold Counter.invariant at ok
  split at ok <;> try contradiction
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  rw [mean,(fieldAt (v := empty) a).2,(fieldAt (v := empty) b).2]
  simp [meanBinary,intOp,judgedYes,compared]

theorem reads (ok : Counter.invariant layout 2 e = true) (r s : Int) :
    localRead (stats r s) e = some (decide (s ≤ r)) := by
  unfold Counter.invariant at ok
  split at ok <;> try contradiction
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  rw [localRead,(fieldAt a).1,(fieldAt b).1]
  rfl

theorem validRead (decl : Record.known p) (ok : Counter.invariant layout 2 e = true)
    (typed : Static.Has p false (.Refined 2) v) :
    localRead v e = some true ↔ StatsRefinement.Valid p 2 v := by
  obtain ⟨r,s,rfl,lo,hi⟩ := (StatsRefinement.typed_iff decl).mp typed
  rw [StatsRefinement.pair_iff decl]
  change localRead (stats r s) e = some true ↔ _
  simp only [reads ok,lo,hi,true_and,Option.some.injEq,decide_eq_true_eq]

theorem mismatch (decl : Record.known p) (ok : Counter.invariant layout 2 e = true) :
    Static.Has p false (.Refined 2) (stats 0 1) ∧ (@mean m p w e).yes ∧
    localRead (stats 0 1) e = some false ∧ ¬ StatsRefinement.Valid p 2 (stats 0 1) := by
  have typed : Static.Has p false (.Refined 2) (stats 0 1) :=
    (StatsRefinement.typed_iff decl).mpr ⟨0,1,rfl,rfl,rfl⟩
  refine ⟨typed,oldClause ok,reads ok 0 1,fun real => ?_⟩
  have yes := (validRead decl ok typed).mpr real
  rw [reads ok] at yes
  contradiction

#print axioms oldClause
#print axioms reads
#print axioms validRead
#print axioms mismatch
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Refinements
