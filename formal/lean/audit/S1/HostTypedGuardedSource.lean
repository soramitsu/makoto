import HostTypedGuardedGoals

/-! Decode once and regenerate the complete packet from the original
    program, retaining every source precondition. Neither candidate
    coefficients nor proposed witnesses are trusted. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open Ukehi
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

namespace Generated.Groups
namespace Preconditions
open Ranked.LexRank

def accepts (p : Schema.Program) (h : Symbolic.Table) (n : Nat) : Claim → Bool
  | .obligation g => Symbolic.Guarded.prove p h n g.binders g.hyps g.claim
  | .example a => Symbolic.Guarded.prove p h n [] [] a

def verify (bs : List UInt8) (u : Ranked.LexRank.Groups.Scheme) (h : Symbolic.Table)
    (w : Symbolic.Guarded.Witnesses) (d n : Nat) : Option (Schema.Program × Packet) := do
  let (p,t,ids) ← Generated.Groups.inspect bs u d
  guard (ids.isEmpty && Receipts.Regular.permits p && Symbolic.Guarded.review p h w n &&
    (published t).all (accepts p h n))
  return (p,t)

variable {p : Schema.Program} {t : Packet} {bs : List UInt8} {u : Ranked.LexRank.Groups.Scheme}
    {h : Symbolic.Table} {w : Symbolic.Guarded.Witnesses} {n d : Nat} {M : Meaning} {c : Claim}

theorem verified : verify bs u h w d n = some (p,t) ↔
    Generated.Groups.inspect bs u d = some (p,t,[]) ∧ Receipts.Regular.permits p = true ∧
    Symbolic.Guarded.review p h w n = true ∧ (published t).all (accepts p h n) = true := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Static.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq,
    Bool.and_eq_true,List.isEmpty_iff]
  constructor
  · rintro ⟨_,_,_,pass,_,⟨⟨⟨rfl,reg⟩,reviewOK⟩,all⟩,rfl,rfl⟩
    exact ⟨pass,reg,reviewOK,all⟩
  exact fun ⟨pass,reg,reviewOK,all⟩ => ⟨_,_,_,pass,(),⟨⟨⟨rfl,reg⟩,reviewOK⟩,all⟩,rfl,rfl⟩

theorem laws (ok : verify bs u h w d n = some (p,t)) (eqs : Goal.Follows p M) :
    ∀ c, Symbolic.Guarded.Law p h M c := by
  obtain ⟨pass,_,reviewOK,_⟩ := verified.mp ok
  exact Symbolic.Guarded.laws (accepted.mp (inspected.mp pass).1).2.1 reviewOK eqs

theorem domains (ok : verify bs u h w d n = some (p,t)) {i : Nat} {g : SpecFn}
    (idx : p.specFns[i]? = some g) :
    ∃ xs, w[i]? = some xs ∧ Symbolic.Guarded.signature g xs.length = true ∧
      ∀ m, Symbolic.Guarded.Admitted p m g xs :=
  Symbolic.Guarded.inhabited (verified.mp ok).2.2.1 idx

theorem value (ok : verify bs u h w d n = some (p,t)) (eqs : Goal.Follows p M)
    {i : Nat} {g : SpecFn} {f : Symbolic.Form} {xs : List Int}
    (idx : p.specFns[i]? = some g) (row : h[i]? = some f)
    (sig : Symbolic.Guarded.signature g xs.length = true)
    (pre : Symbolic.Guarded.Admitted p M g xs) :
    @Meaning.value M i (xs.map Image.int) = .int (Symbolic.Form.run xs f) :=
  laws ok eqs (i,xs.map Image.int) rfl idx row sig pre

theorem discharged (ok : verify bs u h w d n = some (p,t)) : AllGoals p t := by
  intro m eqs q mem
  letI : Meaning := m
  have hit := List.all_eq_true.mp (verified.mp ok).2.2.2 q mem
  cases q with
  | obligation g => exact Symbolic.Guarded.valid eqs (laws ok eqs) hit
  | «example» a =>
    intro ρ
    exact Symbolic.Guarded.proved eqs (laws ok eqs)
      (by simp : ∀ v ∈ ([] : List Var), Fit p false v.ty (ρ v.name))
      (by simp : ∀ g ∈ ([] : List Term), g.holds p ρ) hit

theorem source (ok : verify bs u h w d n = some (p,t)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ generate p = some t ∧
    Goal.Follows p (Ranked.LexRank.Groups.model p u) ∧
    (∀ c, Symbolic.Guarded.Law p h (Ranked.LexRank.Groups.model p u) c) ∧
    (∀ c ∈ published t, NonemptyContext p (names c)) ∧
    (∀ g ∈ extra t, NonemptyContext p g.binders) ∧
    AllGoals p t ∧ Discharged.Valid p t := by
  have pass := (verified.mp ok).1
  have goals := discharged ok
  obtain ⟨same,gen,model,pub,internal,_⟩ := concrete pass
  exact ⟨same,gen,model,laws ok model,pub,internal,goals,(Generated.Groups.source
    (inspected.mp pass).1).2.2.2.1.mp goals⟩

theorem correct (ok : verify bs u h w d n = some (p,t)) :
    Ranked.Correct p ∧
    (∀ m, Goal.Follows p m → @Cooperative.Network.Typed.Contracts.Correct m p) ∧
    ∀ drivers, Coverage.Transcript.Certified bs p drivers := by
  obtain ⟨pass,reg,_⟩ := verified.mp ok
  have checked := (inspected.mp pass).1
  have goals := discharged ok
  obtain ⟨raw,typed⟩ := ordinary checked reg goals
  exact ⟨raw,typed,Generated.Groups.correct checked goals⟩

#print axioms verified
#print axioms laws
#print axioms domains
#print axioms value
#print axioms discharged
#print axioms source
#print axioms correct
end Preconditions
end Generated.Groups
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
