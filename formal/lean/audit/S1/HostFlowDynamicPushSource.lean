import HostFlowDynamicPushPolicy
import HostMixedDeclaration

/-! This semantic audit consumes only the original Core bytes and bounds.
    It has no witness or release identity. Specifications, lemmas and
    examples outside the supported function contracts cause rejection. -/
namespace Makoto.S1.HostReserve.VC.PushAudit
open Schema Raw Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels

def admissible (p : Schema.Program) (k : Nat) : Bool :=
  p.specFns.isEmpty && p.lemmas.isEmpty && p.examples.isEmpty &&
  (p.fns.any fun f => f.body.isSome) && p.fns.all (policy p k)

def verify (bs : List UInt8) (b : Budget) (k : Nat) : Option Schema.Program := do
  let p ← Raw.decodeAll bs
  guard (admissible p k && Bridge.declarations p && GateRaw.Drive.bodyless p &&
    Bounded.closed p && rows p b k)
  return p

variable {bs : List UInt8} {b : Budget} {p : Schema.Program} {k : Nat}

theorem verified (ok : verify bs b k = some p) :
    Raw.decodeAll bs = some p ∧ admissible p k = true ∧ rows p b k = true ∧
      ∀ drivers, Coverage.Transcript.Obligations p drivers ∧
        Coverage.Transcript.Certified bs p drivers := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Bool.and_eq_true] at ok
  obtain ⟨p,read,_,⟨⟨⟨⟨checked,decl⟩,hosts⟩,shut⟩,ran⟩,rfl⟩ := ok
  refine ⟨read,checked,ran,?_⟩
  simp only [admissible,Bool.and_eq_true,List.isEmpty_iff] at checked
  obtain ⟨⟨⟨⟨specs,lemmas⟩,examples⟩,_⟩,_⟩ := checked
  intro drivers
  have obligations : Coverage.Transcript.Obligations p drivers := by
    refine ⟨⟨⟨fun _ _ => .unit,fun _ _ => False⟩,?_⟩,?_⟩
    · intro i g args entry
      simp [specs] at entry
    intro m _
    letI : Meaning := m
    refine ⟨?_,fun next => Coverage.liftTable (goals decl hosts shut ran next)⟩
    simp [Package.TranscriptDeclarations,ExampleGoals.TranscriptVerified,specs,lemmas,examples]
  exact ⟨obligations,Coverage.Transcript.correct read obligations⟩

#print axioms verified
end Makoto.S1.HostReserve.VC.PushAudit
