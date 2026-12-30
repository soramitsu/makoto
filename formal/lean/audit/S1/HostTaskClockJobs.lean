import HostTaskClockChoices
import HostMixedProgress

/-! With no parent postconditions, the only work after the forced
    launch is safety and progress for its scheduler suffix. Each
    shorter allowance is decided by the actual entry or scheduler. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (root grant emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {q : Mutex.Start} {d : Request}
    {rest : Mutex.Machine} {why : Raw.Full.Fault} {drivers : Drivers}

open Transcript.Startup (After JobSafe job)
variable {a : HostBox.Request emptyObs} {s : Setup} {n : Nat} {f : Func}

def remaining (p : Schema.Program) (a : HostBox.Request emptyObs) (s : Setup)
    (n : Nat) (worker : Raw.Budget) : Prop :=
  if n ≤ 28 then True
  else if n < 57 then False
  else
    let m := checkedMachine p (recap a n) worker
    After m (.running (s.table.resume 1 10 s.launch)) (JobSafe m)

theorem Ready.result [Meaning] (h : Ready bs p a s) (slot : p.fns[10]? = some f)
    (out : f.ensures = []) (n : Nat) (worker : Raw.Budget) :
    Coverage.Result p (recap a n) f (checkedTail p (recap a n) worker) true
      (Dispatch.read bs (recap a n)) ↔ remaining p a s n worker := by
  unfold remaining
  split
  · rename_i short
    obtain ⟨j,ticks,stop⟩ := h.early short
    rw [stop]
    exact ⟨fun _ => trivial,fun _ => ⟨rfl,rfl⟩⟩
  have room : 28 < n := by omega
  split
  · rename_i short
    have fail := (h.failed room short worker).notSafe (f := f)
    rw [h.opened room] at fail ⊢
    exact ⟨fun safe => fail safe.1,False.elim⟩
  rename_i full
  obtain ⟨g,c,t,opening⟩ := Dispatch.handoff.mp h.start
  have found := opening.function
  have fid : (recap a 38).fid = 10 := h.entry
  rw [fid] at found
  cases Option.some.inj (found.symm.trans slot)
  have start : Opening p (recap a n) s.initial f c t :=
    recapped (a := recap a 38) (m := n) opening (by rw [h.ticks.1];exact room)
  rw [h.opened room]
  let driver := checkedTail p (recap a n) worker
  have good := Transcript.Startup.exactly (rest := driver) start
  have activeId : (recap a n).fid = 10 := h.entry
  rw [activeId] at good
  have steps := h.forced room worker
  rw [through,if_neg full] at steps
  have shift := Transcript.Startup.shift (good := job p f (recap a n) driver) steps
    (fun _ _ step => Transcript.Startup.continues step)
  have law := fun {z} => Transcript.Startup.progress (p := p) (a := recap a n) (rest := driver)
    (z := z) out
  dsimp only
  constructor
  · intro valid z path
    exact law.mp (shift.mp (good.mp valid.1) z path)
  · intro safe
    refine ⟨good.mpr (shift.mpr ?_),fun bad => False.elim (by contradiction)⟩
    intro z path
    exact law.mpr (safe z path)

#print axioms Ready.result
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
