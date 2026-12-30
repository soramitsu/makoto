import HostMixedShutdownPassageFrontier

/-! Spend one place in the prefix at an ordinary listener turn.
    The old U64 word at the actual fetch-add controls the refusal
    branch. A witness at a ready poll enters the verified drain. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Passage.Frontier
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
open Interrupt.Restart (First Front Reached)
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

theorem Prefix.advance {d : Raw.Budget} (h : Prefix p m v (n+1))
    (live : j.pool.tasks.read 1 = some (.live 10 v))
    (running : j.main.cancelled = false) (low : 1 < j.pool.tasks.next)
    (valid : PoolCounter.Valid j.pool) (law : PoolCounter.Law m)
    (ev : Signal.Event p worker d m j k u) (main : Signal.slot k = 1) :
    Drain.Settled p j ∨
      ∃ w, u.pool.tasks.read 1 = some (.live 10 w) ∧ Prefix p m w n := by
  cases h with
  | route done =>
    rcases done.advances live running low valid law ev main with watch|⟨_,_,here,next⟩
    · exact .inl watch
    exact .inr ⟨_,here,.route next⟩
  | localStep away next later =>
    have fire := parentTurn live ev main away
    rw [next] at fire
    obtain ⟨pool,state⟩ := u
    cases fire
    exact .inr ⟨_,rfl,later⟩
  | launch away start resume =>
    have fire := parentTurn live ev main away
    rw [start] at fire
    obtain ⟨pool,state⟩ := u
    cases fire with
    | spawnNo => exact .inr ⟨_,rfl,resume none⟩
    | spawnYes =>
      refine .inr ⟨_,?_,resume (some j.pool.tasks.next)⟩
      simp [Tasks.Table.push,Tasks.Pool.resume,Tasks.Table.put,Nat.ne_of_lt low]
  | add away charge resume =>
    have fire := parentTurn live ev main away
    rw [charge] at fire
    obtain ⟨x,cell,range⟩ := valid.cell
    have eq := Tasks.State.running.inj ((EchoCounter.transition law.add cell).mp fire)
    refine .inr ⟨_,?_,resume x range⟩
    rw [eq]
    rfl

#print axioms Prefix.advance
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
