import HostTaskEchoDiagnosis

/-! The witness can be replayed unchanged against a larger clock
    and depth. This removes the current exhaustion barrier. The
    next operation may still require another safety proof. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Raw
open Mutex (Start Table)
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {f : Func} {b big : Raw.Budget} {a : Advice}
    {s z : Raw.Config Window} {i n : Nat} {q u w : Start} {m : Driver emptyObs}
    {o : Heap.Oracle} {ops : List Nat} {j : Mutex.Accept.Post.Task}
open HostReserve.VC.Package.Echo.Parent (root)
open Mutex.Accept.Continuous (eng aligned)
open Mutex.Accept.WorkerTurn (Mem)
variable {mem out : Mem} {fuel site tick : Nat}


theorem ordinaryPrefix (up : Contains big b)
    (path : Live Raw.machine eng p f b n s mem z out) :
    Live Raw.machine eng p f big n s mem z out := by
  induction path with
  | here => exact .here ..
  | @more n c t u v d go _ ih =>
    have moved := up.step (p := p) (s := c) (a := d.advice) (by rw [go.2.2.1];rfl)
    exact .more (d := d) ⟨go.1,go.2.1,by rw [moved];exact go.2.2.1,go.2.2.2⟩
      (by rw [moved];exact ih)

theorem spare (room : s.ticks < big.steps) : spent Raw.machine big s = false := by
  unfold spent
  split <;> simp [Nat.not_le.mpr room]

theorem WorkerStop.larger (checked : WorkerStop p b q z out)
    (time : b.steps < big.steps) (depth : b.depth ≤ big.depth) :
    spent Raw.machine big z = false ∧
      ∃ f n, p.fns[7]? = some f ∧ Live Raw.machine eng p f big n q.ctrl q.data.host z out := by
  obtain ⟨f,n,found,path⟩ := checked.entry
  exact ⟨spare (by rw [checked.exactTime];exact time),f,n,found,
    ordinaryPrefix ⟨Nat.le_of_lt time,depth⟩ path.live.1⟩

open Mutex.Accept.Post (longer later)
variable {final : Raw.Config Window}

theorem parentRetry (path : Mutex.Accept.Post.Path p j q.ctrl z final)
    (up : Contains big longer) :
    Relay.Entry.Socket.action p o b (Mutex.Accept.Post.suspended q j z) = .fault .limit ∧
    spent Raw.machine big z = false ∧ Passage p big z final := by
  have room : z.ticks < big.steps :=
    Nat.lt_of_lt_of_le (by rw [path.ticks];decide : z.ticks < longer.steps) up.steps
  have slot : (Mutex.Accept.Post.suspended q j z).aux 1 = none := by cases j <;> rfl
  have nonempty : later j ≠ [] := by unfold later;split <;> simp
  exact ⟨parentLimit.mpr ⟨slot,path.spent⟩,spare room,
    (convertedPath path.extended nonempty).larger up⟩

#print axioms ordinaryPrefix
#print axioms spare
#print axioms WorkerStop.larger
#print axioms parentRetry
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
