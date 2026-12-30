import HostMixedAlone

/-! Replay a bounded number of deterministic turns after a differing
    allocation. This is sound only before the first worker. Otherwise
    retain every interleaving from the exact successor table. -/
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


namespace Answers
variable {r : Mutex.Table} {o u : Heap.Oracle} {i tag : Nat} {w : Wrap}
    {start x z : PoolState emptyObs} {rest : Mutex.Machine}


variable {v : Mutex.Start}

def due (d : Mutex.Machine) (steps : Nat) (r : Mutex.Table) (i tag : Nat) (v : Mutex.Start) :=
  let after := r.resume i tag v
  if r.tasks.next = 2 then Duty d (advance d steps after v)
  else After d (.running after) (JobSafe d)

theorem resumed (path : Tasks.Reachable d (Tasks.initial 10 q) (.running r))
    (live : r.tasks.read i = some (.live tag v)) (u : Mutex.Start) (steps : Nat) :
    After d (.running (r.resume i tag u)) (JobSafe d) ↔ due d steps r i tag u := by
  unfold due
  dsimp only
  split
  · rename_i size
    obtain ⟨_,only⟩ := (alone path).2 size
    obtain ⟨rfl,rfl,rfl⟩ := selected only live
    obtain ⟨_,_,_,forced⟩ := forced (m := d) steps .start (only.resume u)
    exact (Startup.shift (good := JobSafe d) forced
      (fun _ y go => ⟨by simp,fun _ same => by cases same; exact ⟨y,go⟩⟩)).trans terminal
  exact Iff.rfl

def Alternatives (p : Schema.Program) (b : Raw.Budget) (o : Heap.Oracle) (rest : Mutex.Machine)
    (q : Mutex.Start) (steps : Nat) :=
  ∀ u r i tag v w, Common p b o u rest (Tasks.initial 10 q) (.running r) →
    r.tasks.read i = some (.live tag v) → wrapper p b v = some w →
    u v.data.next ≠ o v.data.next →
      due (machine p b u rest) steps r i tag (Constructor.result p b v w u)

theorem alternatives (steps : Nat) :
    (∀ u, Differences p b o u rest (Tasks.initial 10 q)) ↔ Alternatives p b o rest q steps := by
  constructor
  · intro pay u r i tag v w prior live site diff
    exact (resumed prior.both.2 live _ steps).mp (pay u r i tag v w prior live site diff)
  intro pay u r i tag v w prior live site diff
  exact (resumed prior.both.2 live _ steps).mpr (pay u r i tag v w prior live site diff)

theorem allAnswers (o : Heap.Oracle) (steps : Nat) :
    (∀ u, let run := machine p b u rest
          After run (Tasks.initial 10 q) (JobSafe run)) ↔
      (let run := machine p b o rest
       Duty run (advance run steps (Clock.pool q) q)) ∧ Alternatives p b o rest q steps := by
  rw [← alternatives]
  constructor
  · intro all
    exact ⟨(residual _ _ _).mp (all o),fun u => (firstDifference (all o)).mp (all u)⟩
  rintro ⟨clean,others⟩ u
  exact (firstDifference ((residual _ _ _).mpr clean)).mpr (others u)

#print axioms resumed
#print axioms alternatives
#print axioms allAnswers
end Answers
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
