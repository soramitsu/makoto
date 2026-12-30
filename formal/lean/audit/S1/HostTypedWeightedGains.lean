import HostTypedWeightedEntry

/-! The new rule preserves every acceptance of the previous rule
    with identical scheme, summaries, witnesses and budgets. The
    concrete program separates their expressive power at these inputs. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open Ukehi
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

namespace Generated.Groups.Combinations
open Ranked.LexRank
open Ranked.LexRank.Symbolic

def trivialCertificate (p : Schema.Program) (t : Packet) : Certificate :=
  ⟨List.replicate p.specFns.length {},List.replicate (published t).length []⟩

variable {p : Schema.Program} {t : Packet} {bs : List UInt8} {u : Ranked.LexRank.Groups.Scheme}
    {h : Symbolic.Table} {w : Guarded.Witnesses} {n d : Nat}

theorem previousReview (ok : Guarded.review p h w n = true) :
    Guarded.Weighted.review p h w (List.replicate p.specFns.length {}) n = true := by
  obtain ⟨hlen,wlen⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hlen,wlen,List.length_replicate⟩,?_⟩
  apply List.all_eq_true.mpr
  rintro ⟨g,i⟩ mem
  have idx := List.mem_zipIdx_iff_getElem?.mp mem
  obtain ⟨f,x,row,ws,good,both⟩ := Guarded.includes ok idx
  apply (Option.any_eq_true ..).mpr
  refine ⟨f,row,(Option.any_eq_true ..).mpr ⟨x,ws,(Option.any_eq_true ..).mpr ⟨{},?_,?_⟩⟩⟩
  · obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp idx
    exact List.getElem?_replicate_of_lt lt
  have arm (b : Bool) : Guarded.Weighted.checkBody p h n g f {} b = true := by
    have z : Guarded.Weighted.Derivation.arm {} b = [] := by cases b <;> rfl
    simp only [Guarded.Weighted.checkBody,z,Guarded.Weighted.extend,Option.any_some]
    exact both b
  exact Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨by rwa [Guarded.Weighted.unchanged],arm false⟩,arm true⟩

theorem previousProof (c : Claim) (ok : Preconditions.accepts p h n c = true) :
    accepts p h n [] c = true := by
  cases c <;> simp only [Preconditions.accepts,Guarded.prove,Guarded.check,
    accepts,Guarded.Weighted.prove,Guarded.Weighted.extend,Option.any_some] at ok ⊢
  all_goals
    rcases Bool.or_eq_true_iff.mp ok with left | right
    · exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inr left)))
    exact Bool.or_eq_true_iff.mpr (.inr right)

theorem previousClaims {qs : List Claim} (ok : qs.all (Preconditions.accepts p h n) = true) :
    transcript p h n qs (List.replicate qs.length []) = true := by
  induction qs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
    rw [List.length_cons,List.replicate_succ,transcript,previousProof c one,ih rest]
    rfl

theorem preserves (ok : Preconditions.verify bs u h w d n = some (p,t)) :
    verify bs u h w (trivialCertificate p t) d n = some (p,t) := by
  obtain ⟨read,reg,body,all⟩ := Preconditions.verified.mp ok
  exact verified.mpr ⟨read,reg,previousReview body,previousClaims all⟩

open Guarded.Weighted

theorem separates :
    verify Sample.core Addition.ranks Sample.hints Sample.witnesses Sample.evidence 64 16 = some (Sample.original,Sample.packet 0) ∧
    Preconditions.verify Sample.core Addition.ranks Sample.hints Sample.witnesses 64 16 = none := by
  refine ⟨Sample.checked,?_⟩
  have read := (verified.mp Sample.checked).1
  simp [Preconditions.verify,read,Sample.strict,Static.guarded]

#print axioms previousReview
#print axioms previousProof
#print axioms previousClaims
#print axioms preserves
#print axioms separates
end Generated.Groups.Combinations
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
