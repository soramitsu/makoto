import WindowsLaunchTapeTotal
import WindowsRetryLaunch

/-! A retrying entry admits a finite, fully replayable invocation
    exactly when a successful nonzero sample occurs. A stream with
    no such sample still stops only at the configured limits. -/
namespace Makoto.S1.Cooperative.Network.Typed.LaunchTape
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
open Raw.Full WindowsSource.Launch HostLive
open GateRaw GateRaw.Entry GateRaw.Entry.Fixed

variable {bs : List UInt8} {p : Schema.Program} {ids : List Nat} {fid : Nat}
    {obs : HostBox.Obs} {w : World} {tape : Machine.Tape obs} {f : Func}

def Returned (bs : List UInt8) (p : Schema.Program) (job : HostBox.Request obs) :=
  ∃ out, HostReserve.entry bs job = .success out ∧ Exact p job out

def Retried (bs : List UInt8) (p : Schema.Program) (f : Func) (w : World)
    (tape : Machine.Tape obs) :=
  ((∀ next o, (∃ s k, Returned bs p (Retry.request w tape next o s k)) ↔ Hit tape) ∧
    (¬ Hit tape → Retry.Waiting bs w tape)) ∧
  ∀ rs x last, samples GateLoop.initial tape rs →
    GateLoop.run GateLive.inputs GateLoop.initial rs = .returned x last [] →
    1 ≤ x ∧ x ≤ 255 ∧ ∃ bound : Nat, ∀ steps fuel, bound ≤ steps → bound ≤ fuel →
      ∀ next o, let job := Retry.request w tape next o steps fuel
        Retry.Paid bs f job (GateLive.charge w rs.length) (drop tape rs.length) ∧
        Returned bs p job

theorem behavior (read : Raw.decodeAll bs = some p) (clear : noTimers p = true)
    (ok : Retry.Behavior bs f w tape) : Retried bs p f w tape := by
  refine ⟨⟨?_,ok.noHit⟩,?_⟩
  · intro next o
    rw [← ok.success next o]
    constructor
    · rintro ⟨s,k,out,hit,_⟩
      exact ⟨s,k,out,hit⟩
    rintro ⟨s,k,out,hit⟩
    exact ⟨s,k,out,hit,fromBytes read clear hit⟩
  intro rs x last found hit
  obtain ⟨lo,hi,bound,all⟩ := ok.eventual rs x last found hit
  refine ⟨lo,hi,bound,?_⟩
  intro s k time fuel next o job
  have paid := all s k time fuel next o
  refine ⟨paid,?_⟩
  obtain ⟨out,ran,_⟩ := paid
  exact ⟨out,ran,fromBytes read clear ran⟩

def Retries (bs : List UInt8) (p : Schema.Program) (ids : List Nat) (fid : Nat) :=
  ∀ f j, (f,j) ∈ entries p ids fid → f.mayDiverge = true →
    j = fid ∧ fid = 6 ∧ Retry.Outcomes bs f ∧
      ∀ (v : Obs) w (rs : Machine.Tape v), Retried bs p f w rs

theorem retry (read : Raw.decodeAll bs = some p) (clear : noTimers p = true)
    (ok : Retry.All bs p ids fid) : Retries bs p ids fid := by
  intro g j slot partialFn
  obtain ⟨idx,root,cases,all⟩ := ok g j slot partialFn
  exact ⟨idx,root,cases,fun v world rs => behavior read clear (all v world rs)⟩

#print axioms behavior
#print axioms retry
end Makoto.S1.Cooperative.Network.Typed.LaunchTape
