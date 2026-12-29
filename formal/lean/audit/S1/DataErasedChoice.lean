import DataErasedCoverage

/-! A proof-only match with a final wildcard or a complete set of
    tests for a typed local. Every arm fact is guarded by its test.
    Payloads may be discarded. Named payloads remain unsupported. -/
namespace Makoto.S1.Raw.Full.Goal.Erased
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192

abbrev Walk := Sym → List GhostStmt → Option Added

def Proved [Meaning] (p : Program) (f : Func) (go : Walk) : Prop :=
  ∀ {σ code d total ℓ ρ s}, go σ code = some d → Sound p total d.goals →
    Holds p f ℓ ρ σ s → ∀ t ∈ d.facts, t.holds p ρ

namespace Choice

def test (p : Program) (ty : Ty) (a : Term) : SpecPattern → Option Term
  | .Wildcard | .Some (some _) => none
  | .Bind k bs => match ty with
    | .Enum _ => do
      guard (bs.all (·.isNone))
      guard ((← partTypes p ty k).length = bs.length)
      variantTest p ty a k
    | _ => none
  | .Some none => match ty with
    | .Option _ => variantTest p ty a 1
    | _ => none
  | .None => match ty with
    | .Option _ => variantTest p ty a 0
    | _ => none
  | .Variant k => match ty with
    | .Enum _ => variantTest p ty a k
    | _ => none
  | other => treeTest p ty a other

def last (p : Program) (f : Func) (σ : Sym) (subject : Spec) (a : Term)
    (prior : List Term) (pat : SpecPattern) : Option Term := do
  if wild pat then return Term.allOf (prior.map Term.not)
  else
    let c ← test p subject.ty a pat
    guard (complete p f σ subject a (prior ++ [c]))
    return c

def learned (c : Term) (d : Added) : Added := ⟨d.facts.map c.imp,d.goals⟩

def arms (p : Program) (f : Func) (subject : Spec) (a : Term) (go : Walk) (σ : Sym) :
    List GhostArm → List Term → Option (List Term × Added)
  | [],_ => none
  | [x],prior => do
    let c ← last p f σ subject a prior x.pattern
    let d ← go (σ.assume c) x.steps
    return ([c],learned c d)
  | x::y::rest,prior => do
    let c ← test p subject.ty a x.pattern
    let d ← go (σ.assume c) x.steps
    let (cs,tail) ← arms p f subject a go σ (y::rest) (prior ++ [c])
    return (c::cs,(learned c d).append tail)

variable [Meaning] {p : Program} {f : Func} {go : Walk} {σ : Sym} {total : Bool}
    {ρ : Valuation} {s : Store} {ℓ : Nat → Nat} {code : List GhostStmt} {d : Added}
    {subject : Spec} {a c : Term} {prior tests : List Term} {cases' : List GhostArm}

theorem guarded (ih : Proved p f go) (ok : go (σ.assume c) code = some d)
    (sound : Sound p total d.goals) (h : Holds p f ℓ ρ σ s) :
    ∀ u ∈ (learned c d).facts, u.holds p ρ := by
  intro u mem
  obtain ⟨x,inside,rfl⟩ := List.mem_map.mp mem
  rw [Term.imp,Term.holdsImp]
  exact fun hit => ih ok sound (h.learn hit) x inside

theorem exhaustive (prior : List Term) (p : Program) (ρ : Valuation) :
    ∃ u ∈ prior ++ [Term.allOf (prior.map Term.not)], u.holds p ρ := by
  by_cases yes : ∃ u ∈ prior, u.holds p ρ
  · obtain ⟨u,mem,hit⟩ := yes
    exact ⟨u,List.mem_append_left _ mem,hit⟩
  refine ⟨_,List.mem_append_right _ (.head _),allHolds.mpr ?_⟩
  intro x mem
  obtain ⟨u,seen,rfl⟩ := List.mem_map.mp mem
  rw [Term.holdsNot]
  exact fun hit => yes ⟨u,seen,hit⟩

theorem finished {pat : SpecPattern} (ok : last p f σ subject a prior pat = some c)
    (h : Holds p f ℓ ρ σ s) : ∃ u ∈ prior ++ [c], u.holds p ρ := by
  unfold last at ok
  split at ok
  · cases ok
    exact exhaustive prior p ρ
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,_,_,tests,rfl⟩ := ok
  exact coveredSlot tests h

theorem covered (ih : Proved p f go) (ok : arms p f subject a go σ cases' prior = some (tests,d))
    (sound : Sound p total d.goals) (h : Holds p f ℓ ρ σ s) :
    (∃ u ∈ prior ++ tests, u.holds p ρ) ∧ ∀ u ∈ d.facts, u.holds p ρ := by
  induction cases',prior using arms.induct generalizing tests d with
  | case1 => simp [arms] at ok
  | case2 x prior =>
    simp only [arms,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨_,made,first,hit,rfl,rfl⟩ := ok
    exact ⟨finished made h,guarded (go := go) ih hit sound h⟩
  | case3 x y rest prior more =>
    simp only [arms,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨t,_,head,hit,⟨cs,last⟩,ran,rfl,rfl⟩ := ok
    obtain ⟨someTest,others⟩ := more t ran sound.right
    exact ⟨by simpa using someTest,List.forall_mem_append.mpr ⟨guarded (go := go) ih hit sound.left h,others⟩⟩

#print axioms exhaustive
#print axioms finished
#print axioms covered
end Choice
end Makoto.S1.Raw.Full.Goal.Erased
