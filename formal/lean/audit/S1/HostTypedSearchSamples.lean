import HostTypedGuardedDomain
import HostTypedDriverEval

/-! Bounded probes of declarations, including every recursive edge
    traversed while taking a sample. Evaluate the original guards at
    the actual arguments before entering any body. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Search
open Schema
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

def enter (p : Schema.Program) (d : Nat) (work : Driver.Run) (i : Nat) (xs : List Int) :
    Option Int := do
  let g ← p.specFns[i]?
  guard (signature g xs.length)
  let rs ← requirements d g (basis g.params.length)
  guard (rs.all (fun r => decide (0 ≤ Form.run xs r)))
  work (.given g (xs.map Image.int)) g.body

def layer (p : Schema.Program) (d : Nat) (work : Driver.Run) (v : View) : Spec → Option Int
  | ⟨.Call i es,.MathInt,_⟩ => do enter p d work i (← Driver.inputs work v es)
  | e => Driver.step p work v e

def run (p : Schema.Program) (d : Nat) : Nat → Driver.Run
  | 0 => fun _ _ => none
  | n+1 => layer p d (run p d n)

def point (p : Schema.Program) (d : Nat) := enter p d (run p d d)

variable {p : Schema.Program} {M : Meaning} {d i : Nat} {xs : List Int} {y : Int} {work : Driver.Run}

theorem entered (ok : enter p d work i xs = some y) :
    ∃ g, p.specFns[i]? = some g ∧ signature g xs.length = true ∧
      (∀ m, Admitted p m g xs) ∧ work (.given g (xs.map Image.int)) g.body = some y := by
  simp only [enter,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
  obtain ⟨g,idx,_,sig,rows,hit,_,pass,result⟩ := ok
  exact ⟨g,idx,sig,fun m => (characterized sig hit).mpr
    (fun r mem => of_decide_eq_true (List.all_eq_true.mp pass r mem)),result⟩

theorem invoked (eqs : Follows p M) (ih : Driver.Faithful p M work)
    (ok : enter p d work i xs = some y) : @Meaning.value M i (xs.map Image.int) = .int y := by
  obtain ⟨g,atFn,_,_,hit⟩ := entered ok
  exact (eqs i g _ atFn).1.trans (ih hit)

theorem sampled (eqs : Follows p M) (d n : Nat) : Driver.Faithful p M (run p d n) := by
  induction n with
  | zero => intro _ _ _ pass; contradiction
  | succ n ih =>
    intro v e z ok
    rw [run,layer.eq_def] at ok
    split at ok
    · obtain ⟨values,args,hit⟩ := Option.bind_eq_some_iff.mp ok
      rw [mean,if_neg (show isBool p .MathInt ≠ true from Bool.false_ne_true),Driver.supplied ih args]
      exact invoked eqs ih hit
    exact Driver.stepped eqs ih ok

theorem exactPoint (eqs : Follows p M) (ok : point p d i xs = some y) :
    @Meaning.value M i (xs.map Image.int) = .int y :=
  invoked eqs (sampled eqs d d) ok

#print axioms entered
#print axioms invoked
#print axioms sampled
#print axioms exactPoint
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Search
