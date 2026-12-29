import HostCellEntrySuffix

/-! The first two setup instructions in each constructor act on
    one task only. Their numeric cell identities and allocator draw
    are unchanged when the unread host stream is replaced. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

namespace Transcript
variable {rs : Machine.Tape obs} {r : Report obs}

open HostReserve.VC.Package.Echo.Parent (emptyObs root inputsAt)
open Mutex.Accept
open Mutex.Accept.Nested.After.Minimum

variable {chain : Mutex.Chain} {x : Report emptyObs} {replies : Race.Tape}
    {m : Mutex.Machine} {tape : Race.Tape}

open Mutex.Accept.Choices (Forced Solo)
variable {w v : Mutex.Start} {d : Request} {wrap : Wrap} {pool : Mutex.Table}
    {kind : Tasks.Kind} {value : Option Raw.Full.Value}

abbrev init (chain : Mutex.Chain) (tape : Race.Tape) :=
  Mutex.initial (later chain.first.before tape)

theorem alone (w : Mutex.Start) : Solo (Mutex.initial w) w := by
  refine ⟨rfl,fun i ne => ?_⟩
  simp [Mutex.initial,Tasks.Table.push,Tasks.Table.empty,Tasks.Table.put,ne]

theorem firstResult (h : Mutex.Ready p chain) (o : Heap.Oracle) :
    result p root.budget (registered p root.budget chain.first.before (Echo.first chain) 1)
        Echo.mu o = chain.first.sent o := by
  have eq := congrArg (fun r : Mutex.Table => r.tasks.read 1) (Echo.wraps h o)
  exact (Tasks.Thread.live.inj (Option.some.inj eq)).2

theorem secondResult (h : Mutex.Ready p chain) (o : Heap.Oracle) :
    result p root.budget (registered p root.budget (chain.mid o) (Echo.counter (chain.mid o)) 2)
        Echo.word o = chain.sent o := by
  have eq := congrArg (fun r : Mutex.Table => r.tasks.read 1) (Echo.stores h o)
  exact (Tasks.Thread.live.inj (Option.some.inj eq)).2

theorem firstPair (h : Mutex.Ready p chain) (checked : Echo.check p chain = true)
    (o : Heap.Oracle) (m : Mutex.Machine) (rs : Race.Tape) :
    ∃ r, Forced (Echo.run p o m) (init chain rs) 2 (.running r) ∧
      Solo r (later (chain.first.sent o) rs) ∧ r.cells = (chain.first.pool o).cells ∧ r.tasks.next = 2 := by
  have pair := Echo.initial h checked o m
  obtain ⟨path,solo⟩ := Echo.twoSteps (p := p) (o := o) (rest := m)
    (start := init chain rs) (d := Echo.first chain) (x := Echo.mu)
    .start (alone _) (by rw [build]; exact pair.parsed)
    (by rw [register,wrapAt]; exact pair.packed)
  rw [register,respond,show (init chain rs).cells.next = 1 by rfl,firstResult h] at solo
  exact ⟨_,path,solo,rfl,rfl⟩

theorem secondPair (h : Mutex.Ready p chain) (checked : Echo.check p chain = true)
    (one : o 0 = true) (path : Forced (Echo.run p o m) (init chain tape) 3 (.running pool))
    (solo : Solo pool (later (chain.mid o) tape)) (cells : pool.cells = (chain.resumed o).cells) :
    ∃ r, Forced (Echo.run p o m) (init chain tape) 5 (.running r) ∧
      Solo r (later (chain.sent o) tape) ∧ r.cells = (chain.post o).cells ∧ r.tasks.next = pool.tasks.next := by
  have pair := Echo.resumed h checked one m
  obtain ⟨trace,only⟩ := Echo.twoSteps (d := Echo.counter (chain.mid o)) (x := Echo.word)
    path solo (by rw [build]; exact pair.parsed)
    (by rw [register,wrapAt,cells]; exact pair.packed)
  rw [register,respond,cells,show (chain.resumed o).cells.next = 2 by rfl,secondResult h] at only
  refine ⟨_,trace,only,?_,rfl⟩
  change pool.cells.push _ = _
  rw [cells]
  rfl

#print axioms secondPair
#print axioms alone
#print axioms firstResult
#print axioms secondResult
#print axioms firstPair
end Transcript
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
