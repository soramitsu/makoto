import HostGrantedBirthInitial
import HostGrantedListenerNoExit

/-! Establish the uncapped listener invariant from the actual decoded
    handoff at arbitrary fuel, duration and stack depth. Independently
    select the allocation authority at the two publication ticks. -/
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

namespace Metered

open Shallow (tall startNode)

theorem shallow (ctx : Context p (tall req) r x q addr 0)
    (source : Passage.checked p worker slice = true) (lower : Minimum.checked p = true)
    (good : 0 ≤ descriptor x addr) (made : Filled p r x y) (two : req.budget.depth = 2)
    (mk : make p req.budget (startNode req r x q addr y) = some job)
    (room : 19 ≤ slice) (zero : req.next = 0) :
    Start p level minimum slice worker (parentAt (startNode req r x q addr y) job (Decision.code r x q)) := by
  let a := parentAt (startNode req r x q addr y) job (Decision.code r x q)
  have ready : Capacity.ready p = true := by
    simp only [Passage.checked,Bool.and_eq_true] at source
    exact source.1.1.1.1.1.1.1.1.1
  obtain ⟨l,src,_,_⟩ := Passage.observed ctx source
  obtain ⟨z,layout⟩ := src.shape
  obtain ⟨_,loop,_,start⟩ := Shallow.Choice.enter ctx ready good made two mk level
  cases Option.some.inj (loop.symm.trans src.loop)
  have late : 38 ≤ a.ctrl.ticks := by
    change 38 ≤ (position r x q y).ticks + 10
    have paid := Minimum.bound ctx lower made
    omega
  rw [Shallow.same two] at mk
  obtain ⟨high,live,_⟩ := Capacity.start ctx layout good made mk
  have base : Capacity.Frame p r.parent a :=
    ⟨⟨high.caller.fn,high.caller.active,high.caller.views⟩,high.saved,high.back,high.held⟩
  obtain ⟨_,_,_,copy⟩ := Shutdown.Source.verified src.finish layout.fn layout.program
  obtain ⟨_,index,_⟩ := (Option.any_eq_true ..).mp copy
  have enoughSpace := (List.getElem?_eq_some_iff.mp index).choose
  have blank : Blank (store a) := blankStart ctx layout made mk (by omega)
  have slots : LateSlots r.parent a := LateSlots.fromParent ctx layout made mk
  exact ⟨_,_,_,_,_,src,layout,base,live,blank,slots,late,rfl,start,
    Nat.le_trans (Nat.add_le_add_left room _) (Nat.le_max_right _ _),
    congrArg (· + 2) zero⟩

def admitted (p : Schema.Program) (req service : HostBox.Request emptyObs) (v : Mutex.Start) :=
  Publication.granted req service v && (readSetup p req v).any (fun z => z.cap == 0)

def Open (p : Schema.Program) (req service : HostBox.Request emptyObs)
    (minimum slice : Nat) (worker : Raw.Budget) (v : Mutex.Start) :=
  ∃ job body, Publication.Chain p worker
      (Publication.model p req service req.budget.depth minimum slice worker)
      (freshTable v) 6 (Counter.launch v job body) ∧
    Start p req.budget.depth minimum slice worker (parentAt v job body)

theorem handoff (source : Transcript.echo bs = some p)
    (ok : Publication.checked p worker slice = true) (room : 19 ≤ slice)
    (id : req.fid = 10) (args : req.args = []) (zero : req.next = 0)
    (depth : 1 < req.budget.depth) (same : req.budget.depth = service.budget.depth)
    (hit : Dispatch.start p req = .handoff v)
    (gate : admitted p req service v = true) :
    Open p req service minimum slice worker v := by
  suffices checked : TracePrefix.Covers
      (fun u => admitted p req service u = true → Open p req service minimum slice worker u)
      (Dispatch.start p req) by
    rw [hit] at checked
    exact checked gate
  simp only [Publication.checked,Bool.and_eq_true] at ok
  apply TracePrefix.start source ok.1.1 id args depth
  intro r x q addr cap ctx good y filled _ time _ test
  obtain ⟨job,mk,proof⟩ := Publication.opening (level := req.budget.depth) (minimum := minimum)
    (req := req) ctx ok.2 ok.1.2 id same good filled time
  have slots := Publication.readSlots (req := req) ctx ok.2 mk
  simp only [admitted,slots,Bool.and_eq_true,Option.any_some,beq_iff_eq] at test
  obtain ⟨grants,rfl⟩ := test
  have route := proof.path
  rw [if_pos grants] at route
  refine ⟨job,Decision.code r x q,route,?_⟩
  by_cases two : req.budget.depth = 2
  · simp only [reader,Publication.listener,if_pos two] at ctx mk ⊢
    exact shallow ctx ok.2 ok.1.2 good filled two mk room zero
  simp only [reader,Publication.listener,if_neg two] at ctx mk ⊢
  exact initial ctx ok.2 ok.1.2 good filled mk room zero

#print axioms shallow
#print axioms handoff

end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
