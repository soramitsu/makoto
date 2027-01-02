import WindowsPrefixDrive
import WindowsStdinReturn

/-! A worker consumes the first part of the stream. The resumed
    parent starts with the exact suffix returned by the worker.
    Its reads therefore add to the worker's reads. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def grantReads (p : Schema.Program) (b : Raw.Budget) (tr : Spawn.Transfer)
    (cfg : Raw.Config Raw.Window) (r : JoinResults) : Nat :=
  startReads p tr.fid (leftOver b cfg) r.worker +
    reads p b (awake p b cfg r.worker.state.ticks) r.parent.choices

variable {p : Schema.Program} {b : Raw.Budget} {tr : Spawn.Transfer}
    {cfg : Raw.Config Raw.Window} {f : Func} {sizes : Sizes} {dst : Nat} {r : JoinResults}

theorem closeInput (ok : close p b f sizes tr cfg tr.parent dst = some r)
    {i : Calls.Oracle} (same : Agree (grantReads p b tr cfg r) tr.parent.input i) :
    ∃ (a c : Calls.Oracle) (h j : List Calls.State),
      close p b f sizes (Stdin.transferInput tr i) cfg {tr.parent with input := i} dst =
        some ⟨replace r.worker a h,replace r.parent c j⟩ := by
  obtain ⟨worker,parent⟩ := closed ok
  let w := startReads p tr.fid (leftOver b cfg) r.worker
  let n := reads p b (awake p b cfg r.worker.state.ticks) r.parent.choices
  change Agree (w+n) tr.parent.input i at same
  obtain ⟨used,h,entered⟩ := enterInput worker (same.mono (Nat.le_add_right w n))
  have rest : Agree n (Rejoin.write tr.parent dst r.worker).input (drop w i) := by
    change Agree n r.worker.memory.input (drop w i)
    rw [used]
    exact agree_drop same
  obtain ⟨_,j,finished⟩ := driveInput parent rest
  refine ⟨drop w i,drop n (drop w i),h,j,?_⟩
  unfold close
  simp only [Stdin.transferInput,entered]
  exact congrArg (fun a => match a with
    | Outcome.success out => some (JoinResults.mk (replace r.worker (drop w i) h) out)
    | _ => none) finished

#print axioms closeInput
end Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
