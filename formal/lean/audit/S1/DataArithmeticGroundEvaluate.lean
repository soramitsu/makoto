import DataArithmeticGroundScope

/-! Mutually check concrete values and formula truth under a finite
    environment. Propagate a missing result, including through negation. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.ClosedTerms
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

mutual
def value (p : Schema.Program) : Nat → (e : Bindings) → (t : Term) → Option (Known p e t)
  | 0,_,_ => none
  | _+1,e,.var (.bound i) =>
    match h : e i with
    | none => none
    | some d => some ⟨d,by intro _ ρ _ env; exact env i d h⟩
  | _+1,_,.int i => some ⟨.int i,by intro _ ρ _ _; rfl⟩
  | _+1,_,.nil => some ⟨.node .list [],by intro _ ρ _ _; rfl⟩
  | n+1,e,.cons a b => do
    let ⟨x,ax⟩ ← value p n e a
    let ⟨y,by'⟩ ← value p n e b
    return ⟨.node .list (x::y.children),by
      intro _ ρ facts env
      rw [Term.valCons,ax ρ facts env,by' ρ facts env]⟩
  | n+1,e,.node _ l a => do
    let ⟨x,ax⟩ ← value p n e a
    return ⟨.node l x.children,by intro _ ρ facts env; rw [Term.valNode,ax ρ facts env]⟩
  | n+1,e,.len a => do
    let ⟨x,ax⟩ ← value p n e a
    return ⟨.int x.children.length,by intro _ ρ facts env; rw [Term.valLen,ax ρ facts env]⟩
  | n+1,e,.field _ i a => do
    let ⟨x,ax⟩ ← value p n e a
    return ⟨(x.children[i]?).getD .unit,by
      intro _ ρ facts env
      rw [Term.valField,ax ρ facts env]⟩
  | n+1,e,.update _ i a v => do
    let ⟨x,ax⟩ ← value p n e a
    let ⟨y,vy⟩ ← value p n e v
    return ⟨.node .record (x.children.set i y),by
      intro _ ρ facts env
      rw [Term.valUpdate,ax ρ facts env,vy ρ facts env]⟩
  | n+1,e,.set _ a i v => do
    let ⟨x,ax⟩ ← value p n e a
    let ⟨j,ij⟩ ← value p n e i
    let ⟨y,vy⟩ ← value p n e v
    return ⟨.node .list (Goal.replace x.children j.num y),by
      intro _ ρ facts env
      rw [Term.valSet,ax ρ facts env,ij ρ facts env,vy ρ facts env]⟩
  | n+1,e,.part a i j => do
    let ⟨x,ax⟩ ← value p n e a
    let ⟨lo,il⟩ ← value p n e i
    let ⟨hi,jh⟩ ← value p n e j
    return ⟨.node .list (Goal.slice x.children lo.num hi.num),by
      intro _ ρ facts env
      rw [Term.valPart,ax ρ facts env,il ρ facts env,jh ρ facts env]⟩
  | n+1,e,.get ty a i => do
    let ⟨x,ax⟩ ← value p n e a
    let ⟨y,iy⟩ ← value p n e i
    return ⟨nth (Goal.default p ty) x.children y.num,by
      intro _ ρ facts env
      rw [Term.valGet,ax ρ facts env,iy ρ facts env]⟩
  | n+1,e,.neg a => do
    let ⟨x,ax⟩ ← value p n e a
    return ⟨.int (-x.num),by intro _ ρ facts env; rw [Term.valNeg,ax ρ facts env]⟩
  | n+1,e,.bin op a b => do
    let ⟨x,ax⟩ ← value p n e a
    let ⟨y,by'⟩ ← value p n e b
    return ⟨.int (numeric op x.num y.num),by
      intro _ ρ facts env
      rw [Term.valBin,ax ρ facts env,by' ρ facts env]⟩
  | n+1,e,.word op w s a b => do
    let ⟨x,ax⟩ ← value p n e a
    let ⟨y,by'⟩ ← value p n e b
    return ⟨.int (bitwise op w s x.num y.num),by
      intro _ ρ facts env
      rw [Term.valWord,ax ρ facts env,by' ρ facts env]⟩
  | n+1,e,.ite c a b => do
    let ⟨v,cv⟩ ← truth p n e c
    if yes : v = true then
      let ⟨x,ax⟩ ← value p n e a
      return ⟨x,by
        intro _ ρ facts env
        rw [Term.valIte,if_pos ((cv ρ facts env).mpr yes),ax ρ facts env]⟩
    else
      let ⟨x,bx⟩ ← value p n e b
      return ⟨x,by
        intro _ ρ facts env
        rw [Term.valIte,if_neg (mt (cv ρ facts env).mp yes),bx ρ facts env]⟩
  | n+1,e,.app i args => do
    let ⟨x,ax⟩ ← value p n e (Expansion.application p i args)
    return ⟨x,by
      intro _ ρ facts env
      rw [← Expansion.applied facts,ax ρ facts env]⟩
  | _+1,_,_ => none

def truth (p : Schema.Program) : Nat → (e : Bindings) → (t : Term) → Option (Decided p e t)
  | 0,_,_ => none
  | _+1,_,.prop b => some ⟨b,by intro _ ρ _ _; rfl⟩
  | n+1,e,.not a => do
    let ⟨x,ax⟩ ← truth p n e a
    return ⟨!x,by intro _ ρ facts env; simp [ax ρ facts env]⟩
  | n+1,e,.bin .and a b => do
    let ⟨x,ax⟩ ← truth p n e a
    let ⟨y,by'⟩ ← truth p n e b
    return ⟨x && y,by intro _ ρ facts env; simp [ax ρ facts env,by' ρ facts env]⟩
  | n+1,e,.bin .or a b => do
    let ⟨x,ax⟩ ← truth p n e a
    let ⟨y,by'⟩ ← truth p n e b
    return ⟨x || y,by intro _ ρ facts env; simp [ax ρ facts env,by' ρ facts env]⟩
  | n+1,e,.bin .imp a b => do
    let ⟨x,ax⟩ ← truth p n e a
    let ⟨y,by'⟩ ← truth p n e b
    return ⟨!x || y,by
      intro _ ρ facts env
      rw [Term.holdsImp,ax ρ facts env,by' ρ facts env]
      cases x <;> simp⟩
  | n+1,e,.bin .iff a b => do
    let ⟨x,ax⟩ ← truth p n e a
    let ⟨y,by'⟩ ← truth p n e b
    return ⟨x == y,by
      intro _ ρ facts env
      rw [Term.holdsIff,ax ρ facts env,by' ρ facts env]
      cases x <;> cases y <;> simp⟩
  | n+1,e,.bin op a b => do
    comparison p e a b (← value p n e a) (← value p n e b) op
  | n+1,e,.pick ty j name a b c => do
    let ⟨d,atValue⟩ ← value p n e a
    if hit : j.all (tagged ty d == ·) then
      let ⟨v,yes⟩ ← truth p n (opened p e ty name d) b
      return ⟨v,by
        intro _ ρ facts env
        rw [Term.holdsPick,atValue ρ facts env,if_pos hit]
        exact yes _ facts (entered env _ _ _ _)⟩
    else
      let ⟨v,no⟩ ← truth p n e c
      return ⟨v,by
        intro _ ρ facts env
        rw [Term.holdsPick,atValue ρ facts env,if_neg hit]
        exact no ρ facts env⟩
  | n+1,e,.all i .MathInt a => universal p e i a fun j => truth p n (bind e i (.int j)) a
  | n+1,e,.app i args => do
    match h : expand p true i args with
    | none => none
    | some body =>
      let ⟨v,ok⟩ ← truth p n e body
      return ⟨v,by
        intro _ ρ facts env
        exact (asPredicate facts ρ h).trans (ok ρ facts env)⟩
  | _+1,_,_ => none
end

def check (p : Schema.Program) (fuel : Nat) (t : Term) :=
  (truth p fuel (fun _ => none) t).any Subtype.val

theorem holds {p : Schema.Program} [m : Meaning] {fuel : Nat} {t : Term}
    (facts : Follows p m) (ρ : Valuation) (ok : check p fuel t = true) :
    t.holds p ρ := by
  obtain ⟨answer,_,yes⟩ := (Option.any_eq_true ..).mp ok
  exact (answer.property ρ facts (by intro _ _ h; contradiction)).mpr yes

#print axioms value
#print axioms truth
#print axioms holds
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.ClosedTerms
