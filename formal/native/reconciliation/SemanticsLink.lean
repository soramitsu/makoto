import SemanticsLinkRows
import SemanticsDecodeAll

/-! Reconstruct the return obligation from nested, checked control paths.
There is no equality premise between the initial and final flag. -/
namespace NiuePay.SemanticsLink
open SemanticsFlow SemanticsDecode InnerCompletion InnerCleanup
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
noncomputable section

/-- Nested calls must use one of the checked definitions from the transitive closure. -/
def bodies : Bodies := fun f p =>
  ∃ e ∈ roots ++ helpers, e.proc = f ∧ e.blocks = p

theorem certified : Checked bodies := by
  intro f p hit
  obtain ⟨e,_,rfl,rfl⟩ := hit
  exact e.valid

theorem root {i : Nat} {name : String} (key : InnerExitIndex.names[i]? = some name) :
    ∃ e ∈ roots, roots[i]? = some e ∧ e.name = name := by
  rw [← targets,List.getElem?_map] at key
  cases h : roots[i]? with
  | none => simp [h] at key
  | some e => exact ⟨e,List.mem_of_getElem? h,rfl,by simpa [h] using key⟩

/-- No ordinary path starting clear, including arbitrary nested calls
and branch choices, can set the flag in this finite body closure. -/
theorem noPending {e : Entry} (mem : e ∈ roots ++ helpers) {b : Block} {as : List Op} {s : State}
    (trace : Prefix bodies e.proc e.blocks false b as s) : s.pending = false := by
  have body : bodies e.proc e.blocks := ⟨e,mem,rfl,rfl⟩
  have cause := (frames certified trace body (by simp)).2.1
  have safe := List.all_eq_true.mp clear e mem
  simp only [clean,Bool.and_eq_true_iff,Bool.not_eq_true'] at safe
  cases h : s.pending with
  | false => rfl
  | true =>
    have impossible := cause h
    simp [safe.1.1] at impossible

/-- Use the observed final bit directly in the last state of a path to
a return terminator. Only the history of resets is existential. -/
def Returned (e : Entry) (flag : Bool) :=
  ∃ (b : Block) (resets : Nat → Prop), b.exit = .ret ∧
    Prefix bodies e.proc e.blocks false b [] ⟨resets,flag⟩

theorem projected {i : Nat} {target : String} {flag : Bool}
    (key : InnerExitIndex.names[i]? = some target)
    (run : ∀ e ∈ roots, e.name = target → Returned e flag)
    (external : Bool → Bool → Prop) :
    InnerReturns.Run InnerReturns.closed external i false flag := by
  obtain ⟨e,mem,_,name⟩ := root key
  obtain ⟨b,r,_,trace⟩ := run e mem name
  have final : flag = false := noPending (List.mem_append.mpr (.inl mem)) trace
  rw [final]
  exact .empty i false

variable {α β : Type}

/-- Prefix evidence is only required for an actual invocation of an
unchecked body. Checked branches can return with a pending exception. -/
def Trace (m : CPU α β) (name : String) :=
  ∀ args input, ∀ e ∈ roots, e.name = name →
    Returned e (m.c.flag (m.invoke name args (m.enter input)))

/-- Restrict a proof-only relation to the transitions used by the CPU.
This avoids any obligation about calling a body while already pending. -/
def actual (m : CPU α β) : Runtime α β :=
  {m.c with call := fun name args pre post =>
    ∃ input, pre = m.enter input ∧ post = m.invoke name args (m.enter input)}

theorem tracked (m : CPU α β) (target : String) (start : ∀ t, m.c.flag (m.enter t) = false)
    (trace : Trace m target) : Tracks (actual m) target := by
  intro args pre post invoked i key
  obtain ⟨t,rfl,rfl⟩ := invoked
  change InnerReturns.Run InnerReturns.closed m.c.externalStep i
    (m.c.flag (m.enter t)) (m.c.flag (m.invoke target args (m.enter t)))
  rw [start]
  exact projected key (trace args t) m.c.externalStep

structure Laws (m : CPU α β) : Prop where
  cleanup : Preserves m.c
  preload : ∀ input, m.c.state (m.enter input) = input
  start : ∀ input, m.c.flag (m.enter input) = false
  calls : ∀ j args input, let name := (InnerChain.decoder j).target
    m.c.call name args (m.enter input) (m.invoke name args (m.enter input))
  body : ∀ j, Refines m.c (specification m) (InnerChain.decoder j).target
  trace : ∀ j, Trace m (InnerChain.decoder j).target

def restriction (m : Model α β) : Model α β :=
  {m with cpu := {m.cpu with c := actual m.cpu}}

theorem ready (m : Model α β) (law : Laws m.cpu) : Ready (restriction m) := by
  intro j
  refine ⟨?_,?_,tracked m.cpu _ law.start (law.trace j),law.preload,law.start,?_⟩
  · exact ⟨law.cleanup.foreign,law.cleanup.store,law.cleanup.pending,law.cleanup.live⟩
  · intro args pre post start used
    obtain ⟨t,rfl,rfl⟩ := used
    exact law.body j args _ _ start (law.calls j args t)
  · intro args input
    exact ⟨input,rfl,rfl⟩

theorem unchanged (m : Model α β) (other : TopControl.Handler α) (side : Bool) :
    handlers (restriction m) other side = handlers m other side := by
  rfl

open TopControl

theorem wrappers (m : Model α β) (law : Laws m.cpu) (other : Handler α) (depth : Nat) :
    run patched (handlers m other true) depth = run sail (handlers m other false) depth := by
  simpa only [unchanged] using SemanticsDecode.wrappers (restriction m) (ready m law) other depth

theorem steps (m : Model α β) (law : Laws m.cpu) (other : Handler α) (depth count : Nat) :
    Relation.record (run patched (handlers m other true) depth .step []) count =
    Relation.record (run sail (handlers m other false) depth .step []) count := by
  simpa only [unchanged] using SemanticsDecode.steps (restriction m) (ready m law) other depth count

#print axioms certified
#print axioms root
#print axioms noPending
#print axioms projected
#print axioms tracked
#print axioms ready
#print axioms unchanged
#print axioms wrappers
#print axioms steps
end
end NiuePay.SemanticsLink
