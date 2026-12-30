import HostMixedReceiptEcho

/-! For contextual certificates, independently establish the original
    claim from the decoded specification equations and actual premises.
    A singleton is then eligible for replay through the embedded kernel.
    Neither the weights nor a claimed rule name supplies the semantics. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Grounded

open HostReserve.VC.Package

open NativeProof EvidenceReplay

def obligation (p : Schema.Program) (g : Obligation) : Bool :=
  inOrder p g || body p g || declarations p g || echo p g

def statement (p : Schema.Program) (g : Ukehi.Claim) : Bool :=
  Laws.modeled p id && (obligation p (dutyOf g) ||
    match g with
    | .example t => issued p t && examples p
    | _ => false)

def replay (p : Schema.Program) (raw : Bytes) (g : Ukehi.Claim) : Bool :=
  (EvidenceRead.read raw).any fun c =>
    decide (c.translation = .contextual) &&
      decide (EvidenceReplay.accept EvidenceRead.read EvidenceWire.canonical Consequences.route
        Consequences.kernel c.toExpected (statement p g) raw = some ())

variable {p : Schema.Program} {g : Ukehi.Claim} {raw : Bytes}

theorem semantic (yes : statement p g = true) :
    (∃ m, Raw.Full.Goal.Follows p m) ∧ ∀ m, Raw.Full.Goal.Follows p m → @Ukehi.Claim.valid m p g := by
  obtain ⟨model,ok⟩ := (Bool.and_eq_true _ _).mp yes
  refine ⟨Laws.existsMeaning model,?_⟩
  intro m eqs
  letI : Meaning := m
  rcases (Bool.or_eq_true _ _).mp ok with main | exampleOk
  · apply asDuty.mp
    simp only [obligation,Bool.or_eq_true] at main
    rcases main with ((order | rule) | decl) | service
    · exact allPairs eqs order
    · exact applied eqs rule
    · exact defined eqs decl
    exact echoChecked eqs service
  cases g with
  | obligation => contradiction
  | «example» t =>
    obtain ⟨hit,checks⟩ := (Bool.and_eq_true _ _).mp exampleOk
    exact issuedAt (produced eqs checks) hit

theorem replayed (yes : replay p raw g = true) :
    ∃ c, c.translation = .contextual ∧
      Accepted EvidenceRead.read EvidenceWire.canonical Consequences.route Consequences.kernel
        c.toExpected true raw c [[[-1]]] ∧
      (∃ m, Raw.Full.Goal.Follows p m) ∧
      ∀ m, Raw.Full.Goal.Follows p m → @Ukehi.Claim.valid m p g := by
  simp only [replay,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨c,read,tag,pass⟩ := yes
  obtain ⟨r,ms,success,_,_⟩ := EvidenceWire.serialized _ _ _ _ _ _ pass
  obtain ⟨_,proved,rfl⟩ := Consequences.selected success.regenerated
  have eq : c = r := Option.some.inj (read.symm.trans success.decoded)
  subst r
  exact ⟨c,tag,by rw [proved] at success; exact success,semantic proved⟩

def joined : Modeled where
  check := replay
  sound := by
    intro p raw g yes
    obtain ⟨_,_,_,_,all⟩ := replayed yes
    exact all

end Receipts.Grounded

#print axioms Receipts.Grounded.semantic
#print axioms Receipts.Grounded.replayed
#print axioms Receipts.Grounded.joined
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
