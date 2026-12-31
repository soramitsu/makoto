import HostTypedDriverProof
import HostTypedGroupAudit

/-! Check the original decoded program and all regenerated obligations.
    No goal table, application values, execution trace, correctness or
    interpretation evidence is supplied as an input. -/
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
namespace Replay

def accepts (p : Schema.Program) (n : Nat) : Claim → Bool
  | .obligation g => Ranked.LexRank.Driver.prove p n g.hyps g.claim
  | .example t => Ranked.LexRank.Driver.prove p n [] t

def verify (bs : List UInt8) (u : Ranked.LexRank.Groups.Scheme) (d n : Nat) :
    Option (Schema.Program × Packet) := do
  let (p,t,ids) ← inspect bs u d
  guard (ids.isEmpty && Receipts.Regular.permits p && (published t).all (accepts p n))
  return (p,t)

variable {p : Schema.Program} {t : Packet} {bs : List UInt8} {u : Ranked.LexRank.Groups.Scheme}
    {n d : Nat} {M : Meaning} {c : Claim}

theorem valid (eqs : Goal.Follows p M) (ok : accepts p n c = true) : @Claim.valid M p c := by
  letI : Meaning := M
  cases c with
  | obligation g =>
    intro ρ _ facts
    exact Ranked.LexRank.Driver.proved eqs facts ok
  | «example» t =>
    intro ρ
    exact Ranked.LexRank.Driver.proved eqs (by simp : ∀ h ∈ ([] : List Term), h.holds p ρ) ok

theorem verified : verify bs u d n = some (p,t) ↔
    inspect bs u d = some (p,t,[]) ∧ Receipts.Regular.permits p = true ∧
    (published t).all (accepts p n) = true := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Static.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq,
    Bool.and_eq_true,List.isEmpty_iff]
  constructor
  · rintro ⟨_,_,_,pass,_,⟨⟨rfl,reg⟩,all⟩,rfl,rfl⟩
    exact ⟨pass,reg,all⟩
  exact fun ⟨pass,reg,all⟩ => ⟨_,_,_,pass,(),⟨⟨rfl,reg⟩,all⟩,rfl,rfl⟩

theorem discharged (ok : verify bs u d n = some (p,t)) : AllGoals p t := by
  have all := (verified.mp ok).2.2
  exact fun _ eqs _ mem => valid eqs (List.all_eq_true.mp all _ mem)

theorem source (ok : verify bs u d n = some (p,t)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ generate p = some t ∧
    Goal.Follows p (Ranked.LexRank.Groups.model p u) ∧
    (∀ c ∈ published t, NonemptyContext p (names c)) ∧
    (∀ g ∈ extra t, NonemptyContext p g.binders) ∧
    AllGoals p t ∧ Discharged.Valid p t := by
  have pass := (verified.mp ok).1
  have goals := discharged ok
  obtain ⟨same,gen,model,pub,internal,_⟩ := concrete pass
  exact ⟨same,gen,model,pub,internal,goals,(Groups.source
    (inspected.mp pass).1).2.2.2.1.mp goals⟩

theorem correct (ok : verify bs u d n = some (p,t)) :
    Ranked.Correct p ∧
    (∀ m, Goal.Follows p m → @Cooperative.Network.Typed.Contracts.Correct m p) ∧
    ∀ drivers, Coverage.Transcript.Certified bs p drivers := by
  obtain ⟨pass,reg,_⟩ := verified.mp ok
  have checked := (inspected.mp pass).1
  have goals := discharged ok
  obtain ⟨raw,typed⟩ := ordinary checked reg goals
  exact ⟨raw,typed,Groups.correct checked goals⟩

theorem entry (ok : verify bs u d n = some (p,t))
    {i : Nat} {f : Func} {body : Raw.Block} {args : List Raw.Full.Value}
    (idx : p.fns[i]? = some f) (code : f.body = some body)
    (admissible : Static.Admissible p f args)
    (pre : @Requires (Ranked.LexRank.Groups.model p u) p f args)
    (input : Calls.Oracle) :
    letI : Meaning := Ranked.LexRank.Groups.model p u
    (∀ b k, Cooperative.Network.Typed.Contracts.Completed p i f args input b k ∨
      ∃ site ticks, Calls.enter p i args b k input = .rejected .limit site ticks) ∧
    (f.mayDiverge = false → ∃ depth steps, ∀ b : Raw.Budget, depth ≤ b.depth → steps ≤ b.steps →
      ∀ k, 10 * b.steps + 4 ≤ k → Cooperative.Network.Typed.Contracts.Completed p i f args input b k) :=
  (correct ok).2.1 _ (source ok).2.2.1 i f body args input idx code admissible pre

#print axioms valid
#print axioms verified
#print axioms discharged
#print axioms source
#print axioms correct
#print axioms entry
end Replay
end Generated.Groups
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
