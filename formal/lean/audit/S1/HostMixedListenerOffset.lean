import HostMixedReplay

/-! For every captured listener the absolute cursor can be eliminated
    without checking a second setup. Keep the original tape suffix,
    allocator answers and stock. Exhausted and refused runs require
    no scheduler hypothesis. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 8192


namespace Startup.Offset
open HostReserve.VC.Package.Echo.Parent (root emptyObs)
open Tasks.Transport (Agrees action)
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {b : Raw.Budget}
    {q u : Mutex.Start} {k n : Nat} {o : Heap.Oracle} {m d : Mutex.Machine}
    {a : HostBox.Request emptyObs} {s : Clock.Setup} {worker : Raw.Budget}


open Entry.Transcript (Report listen agrees turns trial)
variable {fd : Int} {r : Report emptyObs} {rs : Machine.Tape emptyObs}

theorem checkpointAt (r : Report emptyObs) (rs : Machine.Tape emptyObs) (k n i : Nat)
    (o : Heap.Oracle) (f : Func) (t : Store) :
    add k (checkpoint r rs 0 n i (fun j => o (k+j)) f t) = checkpoint r rs k n i o f t := rfl

theorem runtime (read : listen bs fd = some (p,r)) (same : agrees rs r.log)
    (k n i : Nat) (o : Heap.Oracle) (m : Mutex.Machine) :
    let a := actual (input k n i) o rs
    Runtime p a (shift k m) (Dispatch.read bs a) ↔
      Runtime p (origin a) m (Dispatch.read bs (origin a)) := by
  dsimp only
  let localOracle := fun j => o (k+j)
  change _ ↔ Runtime p (actual (input 0 n i) localOracle rs) m
    (Dispatch.read bs (actual (input 0 n i) localOracle rs))
  by_cases early : fd < 0 ∨ n < turns fd ∨ i < Entry.Transcript.allowance fd
  · exact ⟨fun _ => returned (.captured 0 n i read same early) localOracle m,
      fun _ => returned (.captured k n i read same early) o (shift k m)⟩
  obtain ⟨_,_,_,_,f,c,t,boot,_⟩ := Entry.Transcript.listener read
  have opened := fun j (o : Heap.Oracle) =>
    arrived (i := j) (o := o) (n := n) (m := i) read same (by omega) (by omega) (by omega) boot
  rw [opened k o,opened 0 localOracle]
  have h := constructor p (input k n i).budget o (shifted k m)
  have law := replay (x := .running (Clock.pool (checkpoint r rs 0 n i localOracle f t))) h
  rw [Tasks.Transport.state,starts,checkpointAt] at law
  exact law

theorem checked (read : listen bs fd = some (p,r)) (same : agrees rs r.log)
    (k n : Nat) (o : Heap.Oracle)
    (ready : Clock.Ready bs p (origin (actual (input k n 38) o rs)) s)
    (valid : Package.Echo.Entrants.check p = true) (i : Nat) (worker : Raw.Budget) :
    let a := actual (input k n i) o rs
    Runtime p a (shift k (Clock.checkedTail p (origin a) worker)) (Dispatch.read bs a) ↔
      Guard.Verdict p (origin a) s i worker :=
  (runtime read same k n i o _).trans (Guard.runtime ready valid i worker)

#print axioms checkpointAt
#print axioms runtime
#print axioms checked
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
