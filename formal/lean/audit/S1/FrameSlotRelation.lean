import FrameSlotEquivalence

/-! An external interpreter can relate just the live values on its
    accepting paths to the indexed machine. It need not choose a total
    projection, supply storage tags, or expose every cursor iteration
    individually. The storage histories are reconstructed from the
    initial tagged frame and the values observed at each boundary. -/

namespace NativeProof.Frames.Storage
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

open RuntimeRefinement

inductive Segment (p : Program) : Cursor.Machine → Cursor.Machine → Prop where
  | same {x} : Segment p x x
  | step {x y z} (go : Cursor.next p x = some y) (tail : Segment p y z) : Segment p x z

variable {α : Type} {source : Driver α} {p : Program} {f : TypedFn}
    {calls : Calls} {x : Machine} {u v : Cursor.Machine}

/-- There may be several representations for a source state.
    An edge on an accepting path may correspond to zero or more
    iterations, with no new bound assumed on its length. -/
structure Relation (source : Driver α) (p : Program) (f : TypedFn) where
  relates : α → Cursor.Machine → Prop
  initial : ∀ c w n s, Admission.Generated c w n → source.initial c w n s →
    Terminates source s → relates s (Cursor.start f (params c w n))
  advance : ∀ s t u, relates s u → source.advance s t → Terminates source t →
    ∃ v, Segment p u v ∧ relates t v
  done : ∀ s u, relates s u → source.finish s →
    ∃ n finals, u = .returned n (.flag true) finals

theorem recover (path : Segment p u v) (before : x.project = u)
    (tail : ∀ y : Machine, y.project = v → Terminates (driver p f) y) :
    Terminates (driver p f) x := by
  induction path generalizing x with
  | same => exact tail x before
  | step go _ ih =>
    rw [← before] at go
    obtain ⟨y,moved,after⟩ := liftStep go
    exact .next (.inr moved) (ih after tail)

theorem recoverHistory (link : Relation source p f) {s : α}
    (ran : Terminates source s) (same : link.relates s x.project) :
    Terminates (driver p f) x := by
  induction ran generalizing x with
  | endAt finish =>
    obtain ⟨n,finals,done⟩ := link.done _ _ same finish
    cases x with
    | active => cases done
    | returned =>
      cases done
      exact .endAt ⟨_,_,rfl⟩
  | next edge rest ih =>
    obtain ⟨after,path,related⟩ := link.advance _ _ _ same edge rest
    apply recover path rfl
    intro y proj
    apply ih
    rw [proj]
    exact related

theorem recoverCalls (link : Relation source p f)
    (seen : observed source (Admission.trim calls)) : covered p f calls := by
  intro c w n yes
  obtain ⟨s,init,done⟩ := seen c w n yes
  refine ⟨start f (params c w n),rfl,recoverHistory link done ?_⟩
  rw [initial]
  exact link.initial _ _ _ _ yes.1 init done

/-- A projection giving exact tagged states is a special case. -/
def forget (proj : Projection source p f) : Relation source p f where
  relates s u := (proj.state s).project = u
  initial c w n s generated init _ := by
    have first : proj.state s = start f (params c w n) := proj.start _ _ _ _ generated init
    rw [first,initial]
  advance s t _ same edge _ := by
    refine ⟨(proj.state t).project,?_,rfl⟩
    rw [← same]
    rcases proj.step s t edge with eq | moved
    · rw [eq]
      exact .same
    exact .step (Storage.advance moved) .same
  done s _ same finish := by
    obtain ⟨n,finals,done⟩ := proj.finish s finish
    rw [← same,done]
    exact ⟨_,_,rfl⟩

run_cmd do
  checkNativeProofAxioms ``recover
  checkNativeProofAxioms ``recoverHistory
  checkNativeProofAxioms ``recoverCalls
  checkNativeProofAxioms ``forget

end NativeProof.Frames.Storage
