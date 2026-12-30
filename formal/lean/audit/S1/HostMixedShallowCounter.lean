import HostMixedShallowOptions

/-! The counter is allocated on the same trimmed frame, after
    advancing the allocation cursor once. Its publication uses
    the caller or the service independently of the first choice. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.Shallow.Choice
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Offset.Alone
open Wrap (lowerNode)
open FirstWrap
variable {p : Schema.Program} {a v : Mutex.Start} {j : Constructor.Request}
    {req service : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs}
    {minimum slice level : Nat} {worker b u : Raw.Budget} {o : Heap.Oracle}
    {mode : OptionStep.Mode} {g w : Schema.Func}
variable {z : HostBox.Request emptyObs} {n : Nat}

theorem issued (fund : Funding req service z n) (mk : make p z.budget a = some j)
    (clear : a.ctrl.saved = []) (off : Counter.Renew.Off a) (wide : 0 < slice) :
    let d := serving p service level minimum slice worker mode
    (machine p req.budget req.oracle d).dispatch (lowerNode a) =
      .newCell j.cell (fun i => lowerNode (registered p z.budget a j i)) := by
  intro d
  have small : a.ctrl.saved.length < (budget req z).depth := by simp [clear,budget,fund.two]
  have made := makeLower (u := budget req z) mk rfl small
  have same : registered p (budget req z) (lowerNode a) j =
      fun i => lowerNode (registered p z.budget a j i) :=
    funext fun i => Wrap.registration (u := budget req z) mk rfl i
  rw [← same]
  exact Counter.Renew.issued made off wide rfl fund.depth

theorem released (fund : Funding req service z n)
    (wrap : wrapper p z.budget a = some Constructor.Echo.word)
    (small : wrapper p (budget req z) (lowerNode a) = some Constructor.Echo.word)
    (time : a.ctrl.ticks = n+6) (cursor : a.data.next = z.next+1)
    (off : Counter.Renew.Off a) (wide : 0 < slice) :
    let d := serving p service level minimum slice worker mode
    (machine p req.budget req.oracle d).dispatch (lowerNode a) =
      .next (lowerNode (Constructor.result p z.budget a Constructor.Echo.word z.oracle)) := by
  intro d
  have bit : Counter.Renew.policy req service (lowerNode a) = z.oracle (lowerNode a).data.next := by
    change Counter.Renew.policy req service a = z.oracle a.data.next
    rw [Counter.Renew.policy,cursor,fund.second,fund.cursor,Counter.Both.allows,time]
  rw [← resultLower (u := budget req z) wrap rfl]
  exact Counter.Renew.wrapped small off wide rfl fund.depth bit

theorem counterWrap (fund : Funding req service z n)
    (mk : make p z.budget a = some (Counter.request a)) (clear : a.ctrl.saved = [])
    (atSite : a.ctrl.ticks = n+2+3) (cursor : a.data.next = z.next+1)
    (wrap : wrapper p z.budget (registered p z.budget a (Counter.request a) 2) =
      some Constructor.Echo.word)
    (off : Counter.Renew.Off (registered p z.budget a (Counter.request a) 2))
    (wide : 0 < slice) :
    let d := serving p service level minimum slice worker mode
    let v := registered p z.budget a (Counter.request a) 2
    (machine p req.budget req.oracle d).dispatch (lowerNode v) =
      .next (lowerNode (Counter.output p z a)) := by
  have depth : a.ctrl.saved.length < (budget req z).depth := by simp [clear,budget,fund.two]
  have small := (Wrap.wrapperEq (u := budget req z) mk rfl depth 2).trans wrap
  rw [Wrap.registration (u := budget req z) mk rfl] at small
  obtain ⟨_,_,call,_⟩ := (Constructor.prepared mk).source
  exact released fund wrap small (call.tick.trans (congrArg (·+1) atSite)) cursor off wide

#print axioms issued
#print axioms released
#print axioms counterWrap
end Reader.Limit.Decision.Shallow.Choice
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
