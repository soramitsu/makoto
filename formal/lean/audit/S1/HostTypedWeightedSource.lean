import HostTypedWeightedGoals
import HostTypedWeightedLaw

/-! Replay each derivation at its original position. The numbers of
    declaration and obligation proofs must match the program and the
    regenerated packet exactly, including entries with empty steps. -/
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
namespace Combinations
open Ranked.LexRank
open Ranked.LexRank.Symbolic.Guarded

structure Certificate where
  bodies : Weighted.Proofs
  claims : List Weighted.Steps

def accepts (p : Schema.Program) (h : Symbolic.Table) (n : Nat) (steps : Weighted.Steps) :
    Claim → Bool
  | .obligation g => Weighted.prove p h n g.binders g.hyps g.claim steps
  | .example a => Weighted.prove p h n [] [] a steps

def transcript (p : Schema.Program) (h : Symbolic.Table) (n : Nat) :
    List Claim → List Weighted.Steps → Bool
  | [],[] => true
  | q::qs,s::ss => accepts p h n s q && transcript p h n qs ss
  | _,_ => false

def verify (bs : List UInt8) (u : Ranked.LexRank.Groups.Scheme) (h : Symbolic.Table)
    (w : Symbolic.Guarded.Witnesses) (cert : Certificate) (d n : Nat) : Option (Schema.Program × Packet) := do
  let (p,t,ids) ← Generated.Groups.inspect bs u d
  guard (ids.isEmpty && Receipts.Regular.permits p && Weighted.review p h w cert.bodies n &&
    transcript p h n (published t) cert.claims)
  return (p,t)

variable {p : Schema.Program} {t : Packet} {bs : List UInt8} {u : Ranked.LexRank.Groups.Scheme}
    {h : Symbolic.Table} {w : Symbolic.Guarded.Witnesses} {cert : Certificate} {n d : Nat} {M : Meaning} {c : Claim}

theorem covered {qs : List Claim} {ss : List Weighted.Steps}
    (ok : transcript p h n qs ss = true) :
    ss.length = qs.length ∧ ∀ q ∈ qs, ∃ s ∈ ss, accepts p h n s q = true := by
  induction qs generalizing ss with
  | nil => cases ss <;> simp [transcript] at ok ⊢
  | cons q qs ih =>
    cases ss with
    | nil => contradiction
    | cons s ss =>
      obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨len,more⟩ := ih rest
      refine ⟨by simp [len],?_⟩
      intro claim inside
      rcases List.mem_cons.mp inside with rfl | tail
      · exact ⟨s,List.mem_cons_self,one⟩
      obtain ⟨u,mem,hit⟩ := more claim tail
      exact ⟨u,List.mem_cons_of_mem _ mem,hit⟩

theorem position {qs : List Claim} {ss : List Weighted.Steps}
    (ok : transcript p h n qs ss = true) {i : Nat} (atClaim : qs[i]? = some c) :
    ∃ s, ss[i]? = some s ∧ accepts p h n s c = true := by
  induction qs generalizing ss i with
  | nil => contradiction
  | cons q qs ih =>
    cases ss with
    | nil => contradiction
    | cons s ss =>
      obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
      cases i with
      | zero => cases atClaim; exact ⟨s,rfl,one⟩
      | succ j => exact ih rest (i := j) atClaim

theorem verified : verify bs u h w cert d n = some (p,t) ↔
    Generated.Groups.inspect bs u d = some (p,t,[]) ∧ Receipts.Regular.permits p = true ∧
    Weighted.review p h w cert.bodies n = true ∧ transcript p h n (published t) cert.claims = true := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Static.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq,
    Bool.and_eq_true,List.isEmpty_iff]
  constructor
  · rintro ⟨_,_,_,pass,_,⟨⟨⟨rfl,reg⟩,reviewOK⟩,all⟩,rfl,rfl⟩
    exact ⟨pass,reg,reviewOK,all⟩
  exact fun ⟨pass,reg,reviewOK,all⟩ => ⟨_,_,_,pass,(),⟨⟨⟨rfl,reg⟩,reviewOK⟩,all⟩,rfl,rfl⟩

theorem laws (ok : verify bs u h w cert d n = some (p,t)) (eqs : Goal.Follows p M) :
    ∀ c, Symbolic.Guarded.Law p h M c := by
  obtain ⟨pass,_,reviewOK,_⟩ := verified.mp ok
  exact Weighted.laws (accepted.mp (inspected.mp pass).1).2.1 reviewOK eqs

theorem domains (ok : verify bs u h w cert d n = some (p,t)) {i : Nat} {g : SpecFn}
    (idx : p.specFns[i]? = some g) :
    ∃ xs, w[i]? = some xs ∧ Symbolic.Guarded.signature g xs.length = true ∧
      ∀ m, Symbolic.Guarded.Admitted p m g xs :=
  Weighted.inhabited (verified.mp ok).2.2.1 idx

theorem value (ok : verify bs u h w cert d n = some (p,t)) (eqs : Goal.Follows p M)
    {i : Nat} {g : SpecFn} {f : Symbolic.Form} {xs : List Int}
    (idx : p.specFns[i]? = some g) (row : h[i]? = some f)
    (sig : Symbolic.Guarded.signature g xs.length = true)
    (pre : Symbolic.Guarded.Admitted p M g xs) :
    @Meaning.value M i (xs.map Image.int) = .int (Symbolic.Form.run xs f) :=
  laws ok eqs (i,xs.map Image.int) rfl idx row sig pre

theorem discharged (ok : verify bs u h w cert d n = some (p,t)) : AllGoals p t := by
  intro m eqs q mem
  letI : Meaning := m
  obtain ⟨steps,_,hit⟩ := (covered (verified.mp ok).2.2.2).2 q mem
  cases q with
  | obligation g => exact Weighted.goalValid eqs (laws ok eqs) hit
  | «example» a =>
    intro ρ
    exact Weighted.proved eqs (laws ok eqs)
      (by simp : ∀ v ∈ ([] : List Var), Fit p false v.ty (ρ v.name))
      (by simp : ∀ g ∈ ([] : List Term), g.holds p ρ) hit

theorem source (ok : verify bs u h w cert d n = some (p,t)) :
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

theorem correct (ok : verify bs u h w cert d n = some (p,t)) :
    Ranked.Correct p ∧
    (∀ m, Goal.Follows p m → @Cooperative.Network.Typed.Contracts.Correct m p) ∧
    ∀ drivers, Coverage.Transcript.Certified bs p drivers := by
  obtain ⟨pass,reg,_⟩ := verified.mp ok
  have checked := (inspected.mp pass).1
  have goals := discharged ok
  obtain ⟨raw,typed⟩ := ordinary checked reg goals
  exact ⟨raw,typed,Generated.Groups.correct checked goals⟩

#print axioms covered
#print axioms position
#print axioms verified
#print axioms laws
#print axioms domains
#print axioms value
#print axioms discharged
#print axioms source
#print axioms correct
end Combinations
end Generated.Groups
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
