import HostTypedRejoinConsume

/-! The worker consumes the parent's remaining byte oracle after the
    parent reaches its wait. Its returned oracle is installed alongside
    the exact scheduler result. The two Live premises account for typed
    ordinary parent computation on each side of the handle switch. -/
namespace Makoto.S1.Cooperative.Network.Typed.Rejoin
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {codes : Codes Raw.Full.Value}
    {x : System Raw.Window Raw.Full.Value} {first last : Raw.Config Raw.Window}
    {a u v : Raw.Config Raw.Window} {fork join : Network.Answer Raw.Full.Value}
    {xs : List (Network.Answer Raw.Full.Value)}
    {tr : Spawn.Transfer} {original s mid : Calls.State} {f : Func}
    {small : Raw.Budget} {fuel n dst k l : Nat} {out : Calls.Good} {h : Handle}

def Reconnected (p : Schema.Program) (b : Raw.Budget) (codes : Codes Raw.Full.Value)
    (x : System Raw.Window Raw.Full.Value) (last : Raw.Config Raw.Window)
    (fork join : Network.Answer Raw.Full.Value) (xs : List (Network.Answer Raw.Full.Value))
    (original s : Calls.State) (tr : Spawn.Transfer) (h : Handle) (dst : Nat) (out : Calls.Good) :=
  h.id = join.arg ∧ Fork.Delivered p b codes x last fork join xs out ∧
    install Raw.machine p last s tr h join.arg out = some (write s dst out) ∧
    Installed p s tr dst out (write s dst out) ∧
    (Calls.engine.books (write s dst out)).Perm (Calls.engine.books original)

theorem transfer (read : Spawn.atSite Raw.machine p first original = some tr)
    (run : Calls.enter p tr.fid tr.args small fuel s.input = .success out)
    (path : Fork.Path p b codes x first last fork join xs)
    (depth : small.depth ≤ b.depth)
    (ticks : (Fork.beforeJoin p b codes x fork xs).pool.spent + 1 + small.steps ≤ b.steps)
    (more : fuel ≤ n)
    (before : Live Raw.machine Calls.engine p f b k a tr.parent u mid)
    (choice : select Raw.machine p u mid tr x.pool.next = some h)
    (after : Live Raw.machine Calls.engine p f b l v mid last s)
    (site : destination Raw.machine p last s tr h join.arg = some dst)
    (apart : Separate s tr) :
    let wide := Calls.More.widened (b.depth - small.depth) out
    Calls.enter p tr.fid tr.args (Fork.balance b (Fork.beforeJoin p b codes x fork xs).pool)
      n s.input = .success wide ∧
    Reconnected p b codes x last fork join xs original s tr h dst wide := by
  obtain ⟨start,returned,ran,done⟩ := Fork.transfer read run path depth ticks more
  exact ⟨ran,(selected choice).id.trans path.handle.symm,done,
    resumed start (parent start before after) apart returned site⟩

theorem contract [Meaning] (read : Spawn.atSite Raw.machine p first original = some tr)
    (valid : Contracts.Correct p) (pre : Requires p tr.fn tr.args)
    (total : tr.fn.mayDiverge = false) (s : Calls.State) :
    ∃ bound : Nat, ∃ answer : Calls.Good,
      Promises p tr.fn tr.args answer.memory.live.store answer.value ∧
      ∀ b codes x last fork join xs, Fork.Path p b codes x first last fork join xs →
        bound ≤ b.depth → (Fork.beforeJoin p b codes x fork xs).pool.spent + 1 + bound ≤ b.steps →
        ∀ f k l a u v mid h dst, Live Raw.machine Calls.engine p f b k a tr.parent u mid →
          select Raw.machine p u mid tr x.pool.next = some h →
          Live Raw.machine Calls.engine p f b l v mid last s →
          destination Raw.machine p last s tr h join.arg = some dst → Separate s tr →
          let wide := Calls.More.widened (b.depth - bound) answer
          Reconnected p b codes x last fork join xs original s tr h dst wide := by
  obtain ⟨bound,answer,post,all⟩ := Fork.contract read valid pre total s.input
  refine ⟨bound,answer,post,?_⟩
  intro b codes x last fork join xs path depth ticks f k l a u v mid h dst before choice after site apart
  obtain ⟨returned,done⟩ := all b codes x last fork join xs path depth ticks
  have start := Spawn.checked read
  exact ⟨(selected choice).id.trans path.handle.symm,done,
    resumed start (parent start before after) apart returned site⟩

#print axioms transfer
#print axioms contract
end Makoto.S1.Cooperative.Network.Typed.Rejoin
