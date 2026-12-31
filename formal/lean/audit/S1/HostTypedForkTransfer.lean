import HostTypedForkPath
import HostTypedSpawnJoin
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

open Raw.Full Raw.Full.Goal
variable {p : Schema.Program} {b : Raw.Budget} {codes : Codes Raw.Full.Value}
    {x : System Raw.Window Raw.Full.Value} {first last : Raw.Config Raw.Window}
    {fork join : Answer Raw.Full.Value} {xs : List (Answer Raw.Full.Value)}
    {fid : Nat} {args : List Raw.Full.Value}

variable {tr : Spawn.Transfer} {s : Calls.State} {input : Calls.Oracle}
    {small : Raw.Budget} {fuel n : Nat} {out : Calls.Good}

/-- An independently checked worker invocation suffices, even if other
    entries in the package create tasks. The child gets the actual values
    from the parent's slots. Neither the transfer nor the worker trace
    needs to be rechecked at a larger budget. -/
theorem transfer (read : Spawn.atSite Raw.machine p first s = some tr)
    (run : Calls.enter p tr.fid tr.args small fuel input = .success out)
    (path : Path p b codes x first last fork join xs)
    (depth : small.depth ≤ b.depth)
    (ticks : (beforeJoin p b codes x fork xs).pool.spent + 1 + small.steps ≤ b.steps)
    (more : fuel ≤ n) :
    let wide := Calls.More.widened (b.depth - small.depth) out
    Spawn.Site Raw.machine p first s tr ∧
    Spawn.Accounted p s tr wide ∧
    Calls.enter p tr.fid tr.args (balance b (beforeJoin p b codes x fork xs).pool)
      n input = .success wide ∧ Delivered p b codes x last fork join xs wide := by
  have site := Spawn.checked read
  have yes := Calls.More.larger (u := balance b (beforeJoin p b codes x fork xs).pool)
    (b := small) depth (by simp only [balance]; omega) more run
  exact ⟨site,Spawn.accounted site yes,yes,pathResult path site.command yes⟩

theorem rejected (read : Spawn.atSite Raw.machine p first s = some tr)
    (live : x.pool.stop = .live) (atPC : x.stack x.pool.current.id = some first)
    (paid : fork.localStep.failed = false) (room : x.pool.spent + 1 ≤ b.steps)
    (no : fork.allocation = false) :
    let y := tick Raw.machine p b codes x fork
    y.pool = answer {x.pool with spent := x.pool.spent + 1} (.handle none) ∧
      ∀ i, i ≠ x.pool.current.id → y.stack i = x.stack i := by
  obtain ⟨pool,_,other⟩ := forked (codes := codes) live atPC (Spawn.checked read).command paid room
  simp [spawn,no] at pool
  refine ⟨pool,fun i ne => ?_⟩
  rw [other i ne,pool]
  simp [answer]

theorem contract [Meaning] (read : Spawn.atSite Raw.machine p first s = some tr)
    (valid : Contracts.Correct p) (pre : Requires p tr.fn tr.args)
    (total : tr.fn.mayDiverge = false) (oracle : Calls.Oracle) :
    ∃ bound : Nat, ∃ answer : Calls.Good,
      Promises p tr.fn tr.args answer.memory.live.store answer.value ∧
      ∀ b codes x last fork join xs, Path p b codes x first last fork join xs →
        bound ≤ b.depth → (beforeJoin p b codes x fork xs).pool.spent + 1 + bound ≤ b.steps →
        let wide := Calls.More.widened (b.depth - bound) answer
        Spawn.Accounted p s tr wide ∧ Delivered p b codes x last fork join xs wide := by
  obtain ⟨bound,res,post,all⟩ := Spawn.joined read valid pre total oracle
  refine ⟨bound,res,post,?_⟩
  intro b codes x last fork join xs path depth enough
  have ok := all (balance b (beforeJoin p b codes x fork xs).pool) bound depth
    (by simp only [balance]; omega) (Nat.le_refl _)
  exact ⟨ok.2.1,pathResult path (Spawn.checked read).command ok.1⟩

#print axioms transfer
#print axioms rejected
#print axioms contract
end Makoto.S1.Cooperative.Network.Typed.Fork
