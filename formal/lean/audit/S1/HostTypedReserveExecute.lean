import HostTypedReserveWorker
import HostTypedAccept
namespace Makoto.S1.Cooperative.Network.Typed
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {obs : HostLive.Machine.Obs} {p : Schema.Program} {a : HostBox.Request obs}
    {out : Raw.Full.Answer Raw.Window (HostBox.Memory obs) Raw.Full.Value}

variable {codes : Codes Raw.Full.Value} {seed : Seed}
    {log : Playback Raw.Window (HostBox.Memory obs) Raw.Full.Value}

def reserveTrace (seed : Seed)
    (out : Raw.Full.Answer Raw.Window (HostBox.Memory obs) Raw.Full.Value) :
    Playback Raw.Window (HostBox.Memory obs) Raw.Full.Value :=
  ⟨final seed out.value out.state.ticks,out.memory,
    supply Raw.Full.unit out.value out.choices,out.history⟩

/-- Host choices are restricted by the contract at the actual request.
    The next allocation decision uses the cursor in the current state. -/
def runReserve (p : Schema.Program) (a : HostBox.Request obs)
    (codes : Codes Raw.Full.Value) (seed : Seed) :
    Option (Playback Raw.Window (HostBox.Memory obs) Raw.Full.Value) :=
  if a.budget.depth = 0 then none else
  match p.fns[a.fid]?,Raw.beginAt Raw.machine p a.fid with
  | some f,some _ =>
    match Raw.Full.Calls.prepare p f a.args with
    | some m => play Raw.machine (HostReserve.engine obs a.oracle) p f a.budget
        codes Raw.Full.unit a.fuel (initial Raw.machine p a.fid seed) (HostBox.start a f m)
    | none => none
  | _,_ => none

theorem runReserveIff (localOps : ∀ f, Local Raw.machine (HostReserve.engine obs a.oracle) p f) :
    runReserve p a codes seed = some log ↔
      ∃ out, HostReserve.enter p a = .success out ∧ log = reserveTrace seed out := by
  unfold runReserve HostReserve.enter
  split
  · simp
  cases index : p.fns[a.fid]? with
  | none => simp
  | some f =>
    cases hit : Raw.beginAt Raw.machine p a.fid with
    | none => simp
    | some q =>
      simp only
      cases init : Raw.Full.Calls.prepare p f a.args with
      | none => simp
      | some m =>
        rw [start seed hit]
        exact exactPlayback (HostReserve.lawful obs a.oracle) (localOps _)

#print axioms runReserveIff
end Makoto.S1.Cooperative.Network.Typed
