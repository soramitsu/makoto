import CoreVCMixedMachine

namespace Makoto.S1.CoreVC.Native.OpenCore
open Bridge
open Machine (Config Label step Prefix Finishes Safe)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open FullTrace (Eval)
open Entry (Answered)

/- Only semantic results mediate the passage to S1. In particular,
neither the number of statements traversed by the generator nor the
depth of a checked dispatch appears in the interface. -/
def Procedures (p : Schema.Program) :=
  ∀ i f, 5 ≤ i → p.entry ≠ some i → p.fns[i]? = some f →
    ∃ b, body f = some b ∧ ∀ args, Admitted f b args →
      ∃ t x es, Calls.Answer f b args t x ∧ (∀ e ∈ es, Answered p e) ∧
      ∀ u ys, Eval p (.block f b.stmts (initial args)) u ys ↔ u = t ∧ ys = es

def Coverage (p : Schema.Program) : Prop :=
  Procedures p ∧ ∃ i f raw t es,
    p.entry = some i ∧ p.fns[i]? = some f ∧ f.body = some raw ∧
    MixedEntry.UnitReturn raw ∧ Frame f t ∧ (∀ e ∈ es, Answered p e) ∧
    ∀ u ys, Eval p (.block f raw.dropLast (initial [])) u ys ↔ u = t ∧ ys = es

theorem fromComplete {p : Schema.Program} (h : FullTrace.Complete p) : Coverage p := by
  refine ⟨?_,h.2⟩
  intro i f idx other pos
  obtain ⟨b,read,_⟩ := h.1 i f idx other pos
  exact ⟨b,read,fun _ adm => FullTrace.procedure h.1 idx other pos read adm⟩

theorem privateRun {p : Schema.Program} (procs : Procedures p) {i : Nat} {args : List Int}
    {f : Schema.Func} {b : Body} (idx : 5 ≤ i) (other : p.entry ≠ some i)
    (pos : p.fns[i]? = some f) (read : body f = some b) (adm : Admitted f b args) :
    ∃ t x es, Calls.Answer f b args t x ∧ (∀ e ∈ es, Answered p e) ∧
      ∀ u ys, Eval p (.block f b.stmts (initial args)) u ys ↔ u = t ∧ ys = es := by
  obtain ⟨_,seen,all⟩ := procs i f idx other pos
  cases Option.some.inj (seen.symm.trans read)
  exact all _ adm

#print axioms fromComplete
#print axioms privateRun
end Makoto.S1.CoreVC.Native.OpenCore
