import WindowsWorkerSequence
import HostScheduleResultHandover

/-! All four observations refer to one answer stream. The task-machine
    replay ends with the same value that the caller receives, and the
    Windows copy is for precisely this waiter and value. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {code : Codes Raw.Full.Value}
    {x : System Raw.Window Raw.Full.Value} {cfg last : Raw.Config Raw.Window}
    {xs : List (Network.Answer Raw.Full.Value)} {tr : Spawn.Transfer}
    {out : Calls.Good} {fuel : Nat} {input : Calls.Oracle}

open Lifecycle.Windows
variable {bs : List UInt8} {depth entry : Nat} {seed : Seed}
    {early : List (Network.Answer Raw.Full.Value)}

def JointRun {entry : Nat} (p : Schema.Program) (b : Raw.Budget) (code : Codes Raw.Full.Value)
    (x : System Raw.Window Raw.Full.Value) (cfg last : Raw.Config Raw.Window)
    (xs : List (Network.Answer Raw.Full.Value)) (fid : Nat)
    (out : Calls.Good) (n : Nat) :=
  let z := run Raw.machine p b code x (Replies xs x.pool.next out)
  Route p b code x cfg last xs fid ∧ AtReturn x p b last out z ∧
    ∃ before a q, Executed p b code x xs out before a q ∧
      Registry.Simulation.Results.Handed Raw.machine p b
        (run Raw.machine p b code x before) z (sleeper x.pool) out.value entry (n + before.length) ∧
      ∀ past s, Links.Trace Links.start past s →
        x.pool.next = (Numbering.decode past).next → s.last + 1 < 2^64 →
        Collected past (s.last + 1) ((Numbering.decode past).key x.pool.current.id) out.value

theorem jointRun
    (checked : Registry.check bs depth entry = some p)
    (arrived : run Raw.machine p b code (initial Raw.machine p entry seed) early = x)
    (path : Path p b code x cfg last (request true) (consume x.pool.next) xs)
    (op : command Raw.machine p cfg = .spawn tr.fid)
    (time : (beforeJoin p b code x (request true) xs).pool.spent = last.ticks)
    (worker : Calls.enter p tr.fid tr.args (leftOver b last) fuel input = .success out) :
    JointRun (entry := entry) p b code x cfg last xs tr.fid out early.length := by
  have steps := route path op time
  obtain ⟨before,a,q,cut⟩ := executed steps worker
  have wake := awakeAt path op time (pathResult (args := tr.args) (fuel := fuel)
    (input := input) path op (by rw [balance,time]; exact worker))
  refine ⟨steps,wake,before,a,q,cut,?_,?_⟩
  · obtain ⟨_,reply,value,child,_,_,wait,live,seen,done⟩ := cut
    have prefixRun : run Raw.machine p b code (initial Raw.machine p entry seed) (early ++ before) =
        run Raw.machine p b code x before := by
      simp only [run,List.foldl_append] at arrived ⊢
      rw [arrived]
    have hand := Registry.Simulation.Results.handover checked seed (early ++ before)
      prefixRun live seen (by rw [child]; exact Nat.ne_of_gt path.high)
      wait path.parent done
    rw [value,List.length_append] at hand
    rw [reply]
    simpa only [run,List.foldl_append,List.foldl_cons,List.foldl_nil] using hand
  · intro past s prior count room
    obtain ⟨workerKey,copied⟩ := collected steps cut prior count room
    rw [workerKey,cut.2.2.1] at copied
    exact copied

#print axioms jointRun
end Makoto.S1.Cooperative.Network.Typed.Fork
