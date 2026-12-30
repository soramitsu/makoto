import HostMixedShutdownPublicationBoth
import HostMixedShallowCapacity

/-! The two-frame reader lowers the parent memory. Its actual
    dispatches still form triples of register, publish, then take
    the option. Keep the trace length and the actual table. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Publication
open Mutex.Accept
open Passage (parkPC retryPC)
variable {f g w : Func} {body : Raw.Block} {fd : Int}
    {cap total n added now : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {a : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {s t r₀ : Mutex.Table} {d : Raw.Budget}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}

open Shallow.Wrap (lowerNode)

theorem triple {cell : Tasks.Cell Raw.Full.Value}
    {cells : Tasks.Table (Tasks.Cell Raw.Full.Value)} {i : Nat}
    {next : Nat → Mutex.Start} {b : Mutex.Start} {bit : Bool}
    (index : cells.next = i)
    (first : m.dispatch a = .newCell cell next)
    (second : m.dispatch (next i) = .next b)
    (third : m.dispatch b = if bit then .next v else .ret (number 2 .U8))
    (initial : Again.atPC a ≠ 72) (middle : Again.atPC (next i) ≠ 72)
    (last : Again.atPC b ≠ 72) :
    if bit then Chain p worker m (Shallow.Choice.single a cells) 3 (Shallow.Choice.single v (cells.push cell))
    else Refused p worker m (Shallow.Choice.single a cells) 2 := by
  have only : Only (Shallow.Choice.single a cells) a := alone a
  let t : Mutex.Table := ⟨((Shallow.Choice.single a cells).resume 1 10 (next i)).tasks,cells.push cell⟩
  let s := t.resume 1 10 b
  have live : Only t (next i) := only.resume _
  have final : s.resume 1 10 v = Shallow.Choice.single v (cells.push cell) := by
    have reached : Only (s.resume 1 10 v) v := (live.resume b).resume v
    exact congrArg (fun tasks => Tasks.Pool.mk tasks (cells.push cell))
      (Counter.sameTasks reached rfl)
  have one : Sole p worker m (Shallow.Choice.single a cells) (some t) := by
    refine ⟨a,only,initial,fun g => ?_⟩
    rw [Signal.select,first]
    subst i
    rfl
  have two : Sole p worker m t (some s) := follow live middle second
  split
  next yes =>
    rw [if_pos yes] at third
    rw [← final]
    exact .more one (.more two (.more (follow (live.resume b) last third) (.done _)))
  next no =>
    rw [if_neg no] at third
    exact ⟨s,.more one (.more two (.done _)),⟨b,live.resume b,last,third⟩⟩

theorem lowered {z : HostBox.Request emptyObs}
    (fund : Shallow.Choice.Funding req service z (position r x q y).ticks)
    (h : Context p z r x q addr cap) (shape : Counter.Layout p r x q g w)
    (filled : Filled p r x y) (mk : make p z.budget (node z r x q addr y) = some job)
    (wide : 3 ≤ slice) :
    let v := lowerNode (node z r x q addr y)
    let m := model p req service level minimum slice worker
    if granted req service v then
      Chain p worker m (freshTable v) 6 (Counter.launch v job (Decision.code r x q))
    else Refused p worker m (freshTable v) (cutoff req service v) := by
  intro v m
  let d := serving p service level minimum slice worker .resuming
  have large := fund.enough
  have enough : (position r x q y).ticks+1 < z.budget.steps := by omega
  have positive : 0 < slice := by omega
  obtain ⟨which,cell⟩ := FirstWrap.Renew.slot h shape.options filled (by omega) mk
  have first := Shallow.Choice.issue fund mk rfl rfl d
  have wrap := FirstWrap.packed h (FirstWrap.sites h shape.options).1 mk which cell enough
  have second := Shallow.Choice.wrapped (mode := .resuming) (minimum := minimum)
    (level := level) (worker := worker) fund mk rfl rfl rfl wrap positive
  have third := Shallow.Choice.mutex (mode := .resuming) (service := service)
    (minimum := minimum) (level := level) (worker := worker)
    h shape.options filled mk enough wide req.budget req.oracle
  obtain ⟨_,_,call,_⟩ := (Constructor.prepared mk).source
  have ctrl := FirstWrap.positionAfter h (FirstWrap.sites h shape.options).1 enough job
  have left := triple (p := p) (worker := worker) (cells := Tasks.Table.empty) (i := 1)
    rfl first second third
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
  have atEnd := Counter.positionAfter (addr := addr) shape large job
  have scan := (FirstWrap.sites h shape.options).2.2.2.2.2
  have right := triple (p := p) (worker := worker) (cells := Tasks.Table.empty.push job.cell)
    (i := 2) rfl fourth fifth sixth
    (by change Again.atPC b ≠ 72; rcases off.1 with x|x <;> unfold Again.atPC <;> omega)
    (by change Again.atPC (registered p z.budget b (Counter.request b) 2) ≠ 72
        rcases after.1 with x|x <;> unfold Again.atPC <;> omega)
    (fun bad => (by decide : OptionStep.chooseAt .atomic ≠ 72)
      ((OptionStep.away (v := Counter.output p z b) atEnd scan).1.symm.trans bad))
  have one : z.oracle z.next = Both.allows req service v.ctrl.ticks 1 0 := fund.first
  have two : z.oracle (z.next+1) = Both.allows req service v.ctrl.ticks 6 1 := fund.second
  rw [one] at left
  rw [two] at right
  cases yes : Both.allows req service v.ctrl.ticks 1 0 with
  | false =>
    simp only [granted,cutoff,yes,Bool.false_and,Bool.false_eq_true,if_false] at left ⊢
    exact left
  | true =>
    rw [if_pos yes] at left
    cases ok : Both.allows req service v.ctrl.ticks 6 1 with
    | true =>
      rw [if_pos ok] at right
      simp only [granted,yes,ok,Bool.and_self,if_true]
      exact left.append right
    | false =>
      simp only [granted,cutoff,yes,ok,Bool.and_false,Bool.false_eq_true,if_false,if_true] at right ⊢
      obtain ⟨s,rest,no⟩ := right
      exact ⟨s,left.append rest,no⟩

#print axioms triple
#print axioms lowered
end Publication
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
