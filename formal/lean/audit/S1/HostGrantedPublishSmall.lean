import HostGrantedPublishDeepCounter

/-! Recover all six actual dispatches after lowering the two-frame reader.
    Cursor and owners are determined before the scheduler starts. -/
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

open Projected.Grant
open Raw.Full.SharedHeap.Schedule Raw.Full.SharedHeap.Schedule.Lifetime
namespace Automatic
variable {s t u : Mutex.Table} {a b c d e f : Mutex.Start}
    {n i : Nat} {h k : SharedHeap.State} {cs : List Sweep.Change}

variable {z : HostBox.Request emptyObs} {cap : Nat} {g w : Schema.Func}
open Shallow.Wrap (lowerNode)
local notation "v0" => node z r x q addr y
local notation "v1" => registered p z.budget v0 job 1
local notation "v2" => FirstWrap.publishedAt p z v0 job
local notation "v3" => Counter.start p z r x q addr y job
local notation "v4" => registered p z.budget v3 (Counter.request v3) 2
local notation "v5" => Counter.output p z v3
local notation "v6" => Counter.parentAt v0 job (Decision.code r x q)

theorem small
    (fund : Shallow.Choice.Funding req service z (position r x q y).ticks)
    (h : Context p z r x q addr cap) (shape : Counter.Layout p r x q g w)
    (filled : Filled p r x y) (mk : make p z.budget (node z r x q addr y) = some job)
    (wide : 3 ≤ slice) (zero : req.next = 0)
    (one : Both.allows req service (position r x q y).ticks 1 0 = true)
    (two : Both.allows req service (position r x q y).ticks 6 1 = true) :
    let m := Publication.model p req service level minimum slice worker
    Route (Interrupt.driver p level minimum slice worker m) 1 (lowerNode v0) initial plan := by
  intro m
  let d := serving p service level minimum slice worker .resuming
  have large := fund.enough
  have enough : (position r x q y).ticks+1 < z.budget.steps := by omega
  have positive : 0 < slice := by omega
  obtain ⟨which,cell⟩ := FirstWrap.Renew.slot h shape.options filled (by omega) mk
  have yes := fund.first.trans one
  have again := fund.second.trans two
  apply combine (p := p) (r := r) (x := x) (q := q) (addr := addr)
    (job := job) (y := y) (F := lowerNode)
    (layout (fund.cursor.trans zero) yes again which cell) lower
  · have first := Shallow.Choice.issue fund mk rfl rfl d
    have wrap := FirstWrap.packed h (FirstWrap.sites h shape.options).1 mk which cell enough
    have second := Shallow.Choice.wrapped (mode := .resuming) (minimum := minimum)
      (level := level) (worker := worker) fund mk rfl rfl rfl wrap positive
    have third := Shallow.Choice.mutex (mode := .resuming) (service := service)
      (minimum := minimum) (level := level) (worker := worker)
      h shape.options filled mk enough wide req.budget req.oracle
    dsimp only at third
    rw [if_pos yes] at third
    obtain ⟨_,_,call,_⟩ := (Constructor.prepared mk).source
    have ctrl := FirstWrap.positionAfter h (FirstWrap.sites h shape.options).1 enough job
    exact triple (i := 1) first second third
      (fun bad => (by decide : 12 ≠ 72)
        ((call.site.trans (congrArg Constructor.Site.pos which)).symm.trans bad))
      (fun bad => (by decide : 13 ≠ 72)
        ((Constructor.fetched (Constructor.verified wrap).fetched).site.symm.trans bad))
      (fun bad => (by decide : OptionStep.chooseAt .mutex ≠ 72)
        ((OptionStep.away ctrl (FirstWrap.sites h shape.options).2.2.2.2.1).1.symm.trans bad))
  let b := Counter.start p z r x q addr y job
  have made : make p z.budget b = some (Counter.request b) :=
    Counter.construct h shape mk which (by omega)
  have other := Counter.packed h shape mk which large
  have off : Counter.Renew.Off b := Counter.Renew.initial shape
  have after : Counter.Renew.Off (registered p z.budget b (Counter.request b) 2) :=
    Counter.Renew.following shape (by omega) job
  have fourth := Shallow.Choice.issued (mode := .resuming) (minimum := minimum) (level := level)
    (worker := worker) fund made rfl off positive
  have fifth := Shallow.Choice.counterWrap (mode := .resuming) (minimum := minimum)
    (level := level) (worker := worker) fund made rfl rfl rfl other after positive
  have sixth := Shallow.Choice.counter (mode := .resuming) (service := service)
    (minimum := minimum) (level := level) (worker := worker)
    h shape filled mk which large wide req.budget req.oracle
  dsimp only at sixth
  rw [if_pos again] at sixth
  have atEnd := Counter.positionAfter (addr := addr) shape large job
  have scan := (FirstWrap.sites h shape.options).2.2.2.2.2
  exact triple (i := 2) fourth fifth sixth
    (by change Again.atPC b ≠ 72; rcases off.1 with x|x <;> unfold Again.atPC <;> omega)
    (by change Again.atPC (registered p z.budget b (Counter.request b) 2) ≠ 72
        rcases after.1 with x|x <;> unfold Again.atPC <;> omega)
    (fun bad => (by decide : OptionStep.chooseAt .atomic ≠ 72)
      ((OptionStep.away (v := Counter.output p z b) atEnd scan).1.symm.trans bad))

#print axioms small

end Automatic

end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
