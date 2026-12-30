import HostMixedFirstMove

/-! At a decoded send with a fresh id above the main task, exactly
    two pool obligations remain. They start after the parent has
    consumed the refusal or grant. No worker-first premise is needed. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace FirstPair
variable {obs : Machine.Obs} {m : Driver obs} {r : Pool obs}
    {v q c : Node obs} {j : Nat}

open Mutex.Accept
open Listener.Configured (time send frame)
open Listener.Configured.Reply
variable {p : Schema.Program} {caller worker : Raw.Budget} {q₀ u child : Mutex.Start}
    {level minimum slice : Nat} {base : Mutex.Machine} {o : Heap.Oracle}
    {s : Mutex.Table}

def both (m : Mutex.Machine) (s : Mutex.Table) (u child no yes : Mutex.Start) : Prop :=
  let refused := Tasks.Selection.fork s 1 10 14 child (Mutex.Accept.back u) false
  let granted := Tasks.Selection.fork s 1 10 14 child (Mutex.Accept.back u) true
  Offset.Alone.Safe m (.running (refused.resume 1 10 no)) ∧
    Offset.Alone.Safe m (.running (granted.resume 1 10 yes))

theorem immediate (hit : send p ⟨q₀.ctrl.ticks+5,level⟩ worker q₀ = some (u,child))
    (ok : Listener.Configured.Reply.checked p = true)
    (read : source q₀ = true) (free : EchoDetach.Free (frame q₀)) (wide : 4 ≤ slice)
    (fallback : Mutex.Machine) (s : Mutex.Table) (bound : 1 < s.tasks.next) :
    let m := machineAt p level minimum slice worker base caller o
    let returned := fun j => Resumed p (time level minimum slice (Mutex.Accept.back u j)) u j
    ∃ no yes, returned none no ∧ returned (some s.tasks.next) yes ∧
      (Reader.Limit.Decision.FirstWrap.Counter.Capacity.Response.offered p level worker
        fallback m s q₀ ↔ both m s u child no yes) := by
  intro m returned
  obtain ⟨no,refuse,paid⟩ := scheduled hit ok read free wide none level minimum base caller o
  obtain ⟨yes,grant,granted⟩ := scheduled hit ok read free wide
    (some s.tasks.next) level minimum base caller o
  refine ⟨no,yes,paid,granted,?_⟩
  unfold Reader.Limit.Decision.FirstWrap.Counter.Capacity.Response.offered
  rw [hit]
  change replies m s child (Mutex.Accept.back u) ↔ _
  unfold replies both
  dsimp only
  change m.dispatch (Mutex.Accept.back u none) = .next no at refuse
  rw [refuse]
  exact and_congr (single .next (by intro _ h;cases h;rfl)) (FirstPair.grant bound _ grant)

#print axioms immediate
end FirstPair
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
