import HostMixedShutdownJointProgress

/-! To guarantee a wake we only need to inspect states through the
    last possible worker turn. A shorter maximal continuation needs a
    ready endpoint. A longer one has already spent its worker allowance. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
variable {p : Schema.Program} {f : Func} {body : Raw.Block} {fd x : Int}
    {cap total level minimum slice : Nat} {worker caller b : Raw.Budget}
    {o : Heap.Oracle} {v w a : Mutex.Start} {m base : Mutex.Machine}
    {t s r : Mutex.Table} {out : PoolState emptyObs}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
open Listener.Positive (codes)
variable {j u : Signal.Joint} {k : Signal.Choice} {now : Nat} {z : Spans}
    {yes : Bool} {value : Raw.Full.Value}


variable {xs : List Nat} {ks ls : List Turn} {added paid : Nat}
    {service : HostBox.Request emptyObs}

def Response (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (j : Signal.Joint) (xs : List Nat) : Prop :=
  (∀ ks u added, replay p level minimum slice worker m j ks = some (u,added) →
    remaining worker j xs < ks.length ∨ Maximal p level minimum slice worker m u →
    Delivery p level minimum slice worker m j xs ks u added) ∧
  ∃ ks u added, replay p level minimum slice worker m j ks = some (u,added) ∧
    ks.length ≤ remaining worker j xs + 1 ∧
    Delivery p level minimum slice worker m j xs ks u added

theorem window (origin : Signal.Origins p worker m) (law : Duration.ListenerRules p worker m)
    (prior : Signal.Paid p worker j.pool xs)
    (check : before p level minimum slice worker m (remaining worker j xs + 1) j = true)
    (wait : j.main.wait = .park none) (openAt : j.main.result = none) :
    Response p level minimum slice worker m j xs := by
  suffices any : ∀ ks u added, replay p level minimum slice worker m j ks = some (u,added) →
      remaining worker j xs < ks.length ∨ Maximal p level minimum slice worker m u →
      Delivery p level minimum slice worker m j xs ks u added by
    obtain ⟨ks,u,a,hit,len,last⟩ := advanceTo (p := p) (level := level) (minimum := minimum)
      (slice := slice) (worker := worker) (m := m) (remaining worker j xs + 1) j
    exact ⟨any,ks,u,a,hit,len,any ks u a hit
      (last.imp_left (fun h => by rw [h]; exact Nat.lt_succ_self _))⟩
  intro ks u added hit last
  apply delivery origin law prior hit wait openAt
  by_cases long : remaining worker j xs < ks.length
  · exact .inl long
  have ready := (exactPrefix origin law prior).mp check _ _ _ hit (by omega)
  exact .inr (finalState origin ready (last.resolve_left long)).1

theorem afterWait (origin : Signal.Origins p worker m) (law : Duration.ListenerRules p worker m)
    (start : replay p level minimum slice worker m (Signal.fresh v) ls = some (j,paid))
    (check : before p level minimum slice worker m
      (remaining worker j (ls.map slot) + 1 + ls.length) (Signal.fresh v) = true)
    (wait : j.main.wait = .park none) (openAt : j.main.result = none) :
    Response p level minimum slice worker m j (ls.map slot) := by
  have init := Signal.initial p worker v
  have prior := ((recorded origin start).paid law init).1
  have cut := afterPrefix origin law init check start
  rw [Nat.add_sub_cancel] at cut
  exact window origin law prior cut wait openAt

#print axioms window
#print axioms afterWait
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
