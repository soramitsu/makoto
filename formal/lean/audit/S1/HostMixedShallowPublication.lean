import HostMixedShallowFunding

/-! An available caller tick selects the caller's oracle. At equality
    the installed service supplies the tick and the answer instead. -/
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

def budget (req z : HostBox.Request emptyObs) : Raw.Budget :=
  ⟨z.budget.steps,req.budget.depth⟩

theorem issue (fund : Funding req service z n) (mk : make p z.budget a = some j)
    (clear : a.ctrl.saved = []) (atStart : a.ctrl.ticks = n) (d : Mutex.Machine) :
    (machine p req.budget req.oracle d).dispatch (lowerNode a) =
      .newCell j.cell (fun i => lowerNode (registered p z.budget a j i)) := by
  have small : a.ctrl.saved.length < (budget req z).depth := by
    simp [clear,budget,fund.two]
  have made := makeLower (u := budget req z) mk rfl small
  have same : registered p (budget req z) (lowerNode a) j =
      fun i => lowerNode (registered p z.budget a j i) :=
    funext fun i => Wrap.registration (u := budget req z) mk rfl i
  have time : (lowerNode a).ctrl.ticks < req.budget.steps := atStart.symm ▸ fund.time
  rw [Counter.Renew.create (u := req.budget) made rfl time req.oracle d,same]

theorem publication (fund : Funding req service z n)
    (wrap : wrapper p z.budget a = some Constructor.Echo.mu)
    (small : wrapper p (budget req z) (lowerNode a) = some Constructor.Echo.mu)
    (time : a.ctrl.ticks = n+1) (cursor : a.data.next = z.next) (wide : 0 < slice) :
    let d := serving p service level minimum slice worker mode
    (machine p req.budget req.oracle d).dispatch (lowerNode a) =
      .next (lowerNode (Constructor.result p z.budget a Constructor.Echo.mu z.oracle)) := by
  intro d
  rw [← resultLower (u := budget req z) wrap rfl]
  by_cases paid : n+1 < req.budget.steps
  · have room : (lowerNode a).ctrl.ticks < req.budget.steps := time.symm ▸ paid
    have bit : req.oracle (lowerNode a).data.next = z.oracle (lowerNode a).data.next := by
      change req.oracle a.data.next = z.oracle a.data.next
      rw [cursor,fund.first,fund.cursor,Counter.Both.allows,if_pos paid,Nat.add_zero]
    exact Counter.Renew.publish (u := req.budget) small rfl room bit d
  have short : req.budget.steps ≤ (lowerNode a).ctrl.ticks :=
    time.symm ▸ Nat.le_of_not_gt paid
  have bit : service.oracle (lowerNode a).data.next = z.oracle (lowerNode a).data.next := by
    change service.oracle a.data.next = z.oracle a.data.next
    rw [cursor,fund.first,fund.cursor,Counter.Both.allows,if_neg paid,Nat.add_zero]
  exact FirstWrap.Renew.dispatch small short wide fund.depth bit

theorem wrapped (fund : Funding req service z n) (mk : make p z.budget a = some j)
    (clear : a.ctrl.saved = []) (time : a.ctrl.ticks = n) (cursor : a.data.next = z.next)
    (wrap : wrapper p z.budget (registered p z.budget a j 1) = some Constructor.Echo.mu)
    (wide : 0 < slice) :
    let d := serving p service level minimum slice worker mode
    (machine p req.budget req.oracle d).dispatch (lowerNode (registered p z.budget a j 1)) =
      .next (lowerNode (publishedAt p z a j)) := by
  have depth : a.ctrl.saved.length < (budget req z).depth := by simp [clear,budget,fund.two]
  have small := (Wrap.wrapperEq (u := budget req z) mk rfl depth 1).trans wrap
  rw [Wrap.registration (u := budget req z) mk rfl] at small
  obtain ⟨_,_,call,_⟩ := (Constructor.prepared mk).source
  exact publication fund wrap small (call.tick.trans (congrArg (·+1) time)) cursor wide

#print axioms issue
#print axioms publication
#print axioms wrapped
end Reader.Limit.Decision.Shallow.Choice
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
