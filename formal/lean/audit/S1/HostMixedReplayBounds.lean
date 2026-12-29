import HostMixedFuelCertificate

/-! Replay arbitrary captured requests, including tapes outside the
    listener profile. Only a paid synchronization needs the scheduler. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Ceiling
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC (actual)
variable {o : Heap.Oracle} {req : HostBox.Request obs} {q : Node obs}
    {f : Schema.Func} {c : Raw.Config Raw.Window} {t : Store}
open Entry.Transcript (Report capture agrees adjust both required replace unused Matches view)
variable {a : HostReserve.VC.Input} {tape : Machine.Tape obs} {r : Report obs}
    {base : Drivers}

def atBoundary (r : Report obs) (tape : Machine.Tape obs) (i : Nat)
    (stock : List Nat) : Node obs :=
  ⟨r.ctrl,Entry.Transcript.replace r.memory (unused tape r.log) i stock,fun _ => none⟩

theorem boundary (seen : capture p req = some r) (same : agrees tape r.log)
    (o : Heap.Oracle) (i n steps : Nat) :
    ∃ f c t, Boot p req f c t ∧
      let z := recap (adjust req tape o i n) steps
      ∀ d, Runtime p z d (Dispatch.start p z) ↔
        (r.length ≤ n → Entry.Transcript.required r ≤ steps → r.result = none →
          Runtime p z d (.handoff (atBoundary r tape i (HostBox.start z f t).stock))) := by
  obtain ⟨f,c,t,boot,h⟩ := both seen same o i n steps
  refine ⟨f,c,t,boot,?_⟩
  dsimp only at h ⊢
  intro d
  rw [Dispatch.splitEntry]
  split at h
  · rename_i enough
    simp only [Entry.Transcript.Matches] at h
    cases result : r.result with
    | some val =>
      rw [result] at h
      rw [h.1]
      cases run : HostReserve.enter p (recap (adjust req tape o i n) steps) with
      | rejected =>
        have ret := h.2
        rw [run] at ret
        contradiction
      | success out =>
        exact ⟨fun _ _ _ eq => by contradiction,fun _ => trivial⟩
    | none =>
      rw [result] at h
      rw [h.1]
      exact ⟨fun ok _ _ _ => ok,fun ok => ok enough.1 enough.2 rfl⟩
  · rename_i short
    obtain ⟨first,j,ticks,cut⟩ := h
    rw [first,cut]
    exact ⟨fun _ room paid => False.elim (short ⟨room,paid⟩),fun _ => rfl⟩


#print axioms boundary
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Ceiling
