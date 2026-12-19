import MutPath

/-! The join needs scope information for both arms, including one that
cannot execute. Check every fact and all locals in the procedure table.
Bindings outside that table are never inputs to the join. -/
namespace Makoto.S1.Mutable
open Bridge Emit

private def inBounds (n : Nat) : Term → Bool
  | .var i => decide (i < n)
  | .int _ | .bool _ | .truth _ => true
  | .add a b | .sub a b | .mul a b | .eq a b | .ne a b | .lt a b | .le a b
  | .gt a b | .ge a b | .and a b | .or a b | .imp a b | .iff a b => inBounds n a && inBounds n b
  | .not a | .bnot a | .neg a | .decide a => inBounds n a
  | .ite a b c => inBounds n a && (inBounds n b && inBounds n c)

private theorem inBounds_iff (n : Nat) (t : Term) : inBounds n t = true ↔ Within n t := by
  induction t <;> simp_all [inBounds,Within]

def arm (f : Fn) (p q : Cursor) : Option Cursor :=
  let bound := inBounds q.path.decls.length
  if p.path.decls.isPrefixOf q.path.decls && q.path.facts.all bound &&
      (List.range f.base.locals.length).all (fun i => (q.path.vars i).all bound) then
    let vars := fun i => if i < f.base.locals.length then q.path.vars i else none
    some {q with path := {q.path with vars}}
  else none

variable {f : Fn} {p q r : Cursor} {t : State} {σ : Env}

theorem arm_shape (ok : arm f p q = some r) :
    p.path.decls <+: r.path.decls ∧ Scoped r.path ∧
      r.supply = q.supply ∧ r.path.decls = q.path.decls := by
  dsimp only [arm] at ok
  split at ok
  case isFalse => contradiction
  rename_i checks
  simp only [Bool.and_eq_true,List.isPrefixOf_iff_prefix,List.all_eq_true,
    Option.all_eq_true,List.mem_range,inBounds_iff] at checks
  cases ok
  refine ⟨checks.1.1,⟨checks.1.2,?_⟩,rfl,rfl⟩
  intro i u hit
  change (if i < f.base.locals.length then q.path.vars i else none) = some u at hit
  split at hit
  · exact checks.2 i (by assumption) u hit
  · contradiction

theorem arm_real (ok : arm f p q = some r) (h : Realizes q.path t σ) :
    Realizes r.path t σ := by
  dsimp only [arm] at ok
  split at ok
  case isFalse => contradiction
  cases ok
  refine ⟨h.1,h.2.1,?_⟩
  intro i u hit
  change (if i < f.base.locals.length then q.path.vars i else none) = some u at hit
  split at hit
  · exact h.2.2 i u hit
  · contradiction

-- Even a dead arm must respect the incoming binders. Stray slots
-- beyond the local table are discarded before the paths are joined.
theorem arm_controls :
    let f : Fn := ⟨⟨"p",[⟨.source "x" 0,false⟩],1,[],[],.skip,none⟩,[.RefMut],[],.skip,false⟩
    let p : Cursor := { path := { vars := fun _ => some (.var 0)
                                  decls := [("x",.int)], facts := [] }
                        supply := { version := fun _ => 1 } }
    (arm f p p).map (fun r => (r.path.vars 0, r.path.vars 1)) = some (some (.var 0), none) ∧
    (arm f p {p with path.decls := [("y",.int)]}).isNone = true ∧
    (arm f p {p with path.vars := fun _ => some (.var 1)}).isNone = true ∧
    (arm f p {p with path.facts := [.eq (.var 0) (.var 1)]}).isNone = true := by decide

end Makoto.S1.Mutable
