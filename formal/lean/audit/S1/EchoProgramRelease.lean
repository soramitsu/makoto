import EchoProgramWork
import EchoDeclarations

/-! A single interpretation witnesses all the generated questions of
    the reviewed Windows Echo program, including negative examples. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoProgram
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def release (bs : List UInt8) := functions bs && EchoDeclarations.verifyBytes bs

structure AllQuestions (p : Schema.Program) [m : Meaning] : Prop where
  follows : Follows p m
  functions : Settled p
  specs : ∀ i, i < p.specFns.length → ∃ qs, SpecQuestions.goals p i = some qs ∧
    qs.length = 2 ∧ ∀ q ∈ qs, q.obligation.Valid p
  examples : ∃ gs, p.examples.mapM (ExampleGoals.transcript p) = some gs ∧ gs.flatten.length = 40 ∧
    ∀ (ρ : Valuation) r, r ∈ gs.flatten → r.2.holds p ρ

structure Release (p : Schema.Program) : Prop where
  program : Bodies p
  declarations : EchoDeclarations.Bundle p
  model : ∃ m, @AllQuestions p m
  all : ∀ [m : Meaning], Follows p m → AllQuestions p

theorem certified {bs : List UInt8} (ok : release bs = true) :
    ∃ p, (∀ q, Represents bs q ↔ q = p) ∧ Release p := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨p,same,work⟩ := bodies left
  obtain ⟨q,_,idq,decl⟩ := EchoDeclarations.checked right
  have idp := (same q).mp ((idq q).mpr rfl)
  subst q
  have all : ∀ [m : Meaning], Follows p m → AllQuestions p := by
    intro m follows
    refine ⟨follows,work.settled follows,?_,?_⟩
    · intro i lt
      obtain ⟨qs,gen,n,_,valid⟩ := decl.specs.each i lt
      exact ⟨qs,gen,n,valid⟩
    · obtain ⟨gs,proof⟩ := decl.examples
      exact ⟨gs,proof.generated,proof.size,proof.valid (decl.specs.exactModel m follows)⟩
  obtain ⟨m,follows⟩ := work.evidence.model
  exact ⟨p,same,work,decl,⟨m,@all m follows⟩,@all⟩

#print axioms certified
end Makoto.S1.HostLive.StaticFlow.EchoProgram
