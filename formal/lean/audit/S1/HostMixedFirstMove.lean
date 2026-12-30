import HostTaskLocalPrefix
import HostMixedFirstReturned

/-! A parent that locally consumes the launch reply may do so
    immediately. Safety afterwards covers even a worker that fires
    before the parent, with no restriction on its subsequent turns. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace FirstPair
variable {obs : Machine.Obs} {m : Driver obs} {r : Pool obs}
    {v q c : Node obs} {j : Nat}

theorem consume (live : r.tasks.read 1 = some (.live 10 v)) (bound : 1 < r.tasks.next)
    (turn : m.dispatch v = .next q) :
    Safe m (.running r) ↔ Safe m (.running (r.resume 1 10 q)) :=
  Tasks.Local.first live bound turn

theorem covers (live : r.tasks.read 1 = some (.live 10 v)) (bound : 1 < r.tasks.next)
    (child : r.tasks.read j = some (.live 14 c)) (turn : m.dispatch v = .next q) :
    choices m r j v c ↔ Safe m (.running (r.resume 1 10 q)) := by
  rw [returns turn]
  exact ⟨And.left,fun safe => ⟨safe,fun _ fire =>
    later (.step .refl (.schedule child fire)) ((consume live bound turn).mpr safe)⟩⟩

theorem grant (bound : 1 < r.tasks.next) (k : Option Nat → Node obs)
    (turn : m.dispatch (k (some r.tasks.next)) = .next q) :
    let s := Tasks.Selection.fork r 1 10 14 c k true
    choices m s r.tasks.next (k (some r.tasks.next)) c ↔
      Safe m (.running (s.resume 1 10 q)) := by
  intro s
  have parent : s.tasks.read 1 = some (.live 10 (k (some r.tasks.next))) := by
    simp [s,Tasks.Selection.fork,Tasks.Pool.resume,Tasks.Table.push,Tasks.Table.put,
      Nat.ne_of_lt bound]
  have child : s.tasks.read r.tasks.next = some (.live 14 c) := by
    simp [s,Tasks.Selection.fork,Tasks.Pool.resume,Tasks.Table.push,Tasks.Table.put]
  exact covers parent (Nat.lt_succ_of_lt bound) child turn

#print axioms consume
#print axioms covers
#print axioms grant
end FirstPair
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
