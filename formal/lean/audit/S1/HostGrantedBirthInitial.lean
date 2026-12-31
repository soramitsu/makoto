import HostGrantedListenerRoute

/-! Recover the first listener frame from the two actual publications. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Mutex.Accept.Continuous
open Mutex.Accept
open Passage.Frontier.ListenerSteps
open Publication (reader readSetup)
variable {p : Schema.Program} {level minimum slice : Nat} {worker : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service req : HostBox.Request emptyObs}
    {r : Sample emptyObs} {x : Second emptyObs} {q : Decision.Plan} {addr : Int}
    {y : Trial emptyObs} {job : Constructor.Request} {bs : List UInt8}

namespace Passage.Frontier.ListenerSteps.Balance.Handles

theorem initial (ctx : Context p req r x q addr 0)
    (source : Passage.checked p worker slice = true) (lower : Minimum.checked p = true)
    (good : 0 ≤ descriptor x addr) (made : Filled p r x y)
    (mk : make p req.budget (node req r x q addr y) = some job)
    (room : 19 ≤ slice) (cursor : (node req r x q addr y).data.next = 0) :
    Start p level minimum slice worker (parentAt (node req r x q addr y) job (Decision.code r x q)) := by
  let a := parentAt (node req r x q addr y) job (Decision.code r x q)
  have ready : Capacity.ready p = true := by
    simp only [Passage.checked,Bool.and_eq_true] at source
    exact source.1.1.1.1.1.1.1.1.1
  obtain ⟨l,src,_,_⟩ := Passage.observed ctx source
  obtain ⟨z,layout⟩ := src.shape
  obtain ⟨_,loop,_,_,start⟩ := Capacity.enterAt ctx ready good made mk level
  cases Option.some.inj (loop.symm.trans src.loop)
  have late : 38 ≤ a.ctrl.ticks := by
    change 38 ≤ (position r x q y).ticks + 10
    have paid := Minimum.bound ctx lower made
    omega
  obtain ⟨base,live,_⟩ := Capacity.start ctx layout good made mk
  obtain ⟨_,_,_,copy⟩ := Shutdown.Source.verified src.finish layout.fn layout.program
  obtain ⟨_,index,_⟩ := (Option.any_eq_true ..).mp copy
  have enoughSpace := (List.getElem?_eq_some_iff.mp index).choose
  have blank : Blank (store a) := blankStart ctx layout made mk (by omega)
  have slots : LateSlots r.parent a := LateSlots.fromParent ctx layout made mk
  exact ⟨_,_,_,_,_,src,layout,base,live,blank,slots,late,rfl,start,
    Nat.le_trans (Nat.add_le_add_left room _) (Nat.le_max_right _ _),
    congrArg (· + 2) cursor⟩

#print axioms initial
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
