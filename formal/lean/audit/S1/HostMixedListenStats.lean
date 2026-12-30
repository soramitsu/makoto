import HostMixedListenExit
import EchoStatsRun

/-! Call empty_stats at main's restored depth. Its checked standalone
    run returns the zero counters on the current world and tape. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader
variable {p : Schema.Program} {obs : Machine.Obs} {f g : Schema.Func}
    {b u : Raw.Budget} {c z : Raw.Config Raw.Window}
    {s : Machine.Memory obs} {o : Heap.Oracle} {n k : Nat}
    {up : Calls.Nest.Parent} {m : Calls.State}
    {d : Machine.Change obs} {out : Machine.Nest.AnswerOf Raw.Window obs}

namespace Limit
variable {bs : List UInt8} {req : HostBox.Request obs} {r : Sample obs}

namespace Decision
open EchoParent (FailureSpans listenSite status)
open EchoReceive (putOther numberLive numberFree bitLive bitFree)
variable {x : Second obs} {s₀ : Store} {fd : Int} {i : Nat} {t : Schema.Ty}
    {v : Raw.Full.Value}
variable {q : Plan} {addr : Int} {cap : Nat}

def statsChecks (p : Schema.Program) :=
  checks p && StatsRun.verify p && EchoParent.nullary p 15 &&
    p.fns[15]?.any (fun g => typed p g (fresh g)) &&
    Raw.Full.fits p true 64 (.Refined 2) (EchoLock.stats 0 0)

structure Trial (obs : Machine.Obs) where
  child : Schema.Func
  body : Raw.Block
  out : Machine.Nest.AnswerOf Raw.Window obs

def statsBudget (r : Sample obs) : Raw.Budget := ⟨3,r.budget.depth⟩

def startStats (r : Sample obs) (x : Second obs) (g : Schema.Func) : Machine.Memory obs :=
  let state := x.answer.memory
  ⟨Calls.boot g 15 (fresh g) (statsBudget r) state.calls.input,
    Host.charge .listen state.world,Machine.tail state.tape⟩

structure Filled (p : Schema.Program) (r : Sample obs) (x : Second obs) (y : Trial obs) : Prop where
  fn : p.fns[15]? = some y.child
  params : y.child.params = []
  body : y.child.body = some y.body
  ran : drive Raw.machine (Machine.engine obs) p y.child (statsBudget r) 3
    ⟨Raw.start Raw.machine 15 y.body,[],0⟩ (startStats r x y.child) = .success y.out
  value : y.out.value = EchoLock.stats 0 0
  refinement : StatsRefinement.Valid p 2 y.out.value

theorem restored (h : Ran p req r) (ran : Parsed p r x) :
    (receive r x).room = r.budget.depth := by
  have eq := depth ran.run
  have finish := (ReturnSlots.slotsPreserved ran.run).2
  have alone : x.answer.memory.calls.saved = [] :=
    List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp finish).1).1).1
  simp only [start,budget,Calls.boot,Calls.State.depth,alone,List.length_nil] at eq
  have deep := h.deep
  change x.answer.memory.calls.room+1 = r.budget.depth
  omega

theorem construct [Meaning] (h : Ran p req r) (x : Second obs) (ok : statsChecks p = true) :
    ∃ y, Filled p r x y := by
  have pass := ok
  simp only [statsChecks,Bool.and_eq_true] at pass
  obtain ⟨g,fn,params,total⟩ := (StatsRun.verified pass.1.1.1.2).constructorRun
  have deep : 0 < (statsBudget r).depth := Nat.lt_of_lt_of_le (by decide) h.deep
  have ok := total x.answer.memory.calls.input obs (Host.charge .listen x.answer.memory.world)
    (statsBudget r) deep false 3 (by intro; exact ⟨Nat.le_refl _,Nat.le_refl _⟩)
  obtain ⟨_,f,c,t,slot,initial,prep,runs⟩ := ok
  cases Option.some.inj (slot.symm.trans fn)
  cases body : g.body with
  | none => simp [Raw.beginAt,slot,body] at initial
  | some code =>
    simp only [Raw.beginAt,slot,Option.bind_eq_bind,Option.bind_some,body,
      Option.pure_def,Option.some.injEq] at initial
    subst c
    rw [prepared prep] at runs
    specialize runs (Machine.tail x.answer.memory.tape)
    dsimp only at runs
    split at runs
    · cases runs.2
    · rename_i answer run
      exact ⟨⟨g,code,answer⟩,fn,params,body,run,runs.2.1,runs.2.2.2.1⟩

variable {y : Trial obs}

def waiting (r : Sample obs) (x : Second obs) (addr : Int) : Calls.Nest.Parent :=
  ⟨⟨10,tested r x addr,[],[],none⟩,[],some 7⟩

theorem openCall (h : Context p req r x q addr cap) (ok : statsChecks p = true)
    (made : Filled p r x y) :
    Machine.perform p (updated r x (tested r x addr)) create =
        .ok {data := Machine.Nest.lift (waiting r x addr) (startStats r x y.child)} ∧
    Calls.Nest.Valid p (waiting r x addr) ∧
    Calls.shape p (Machine.Nest.lift (waiting r x addr) (startStats r x y.child)).calls = true := by
  have room : 0 < (receive r x).room := by
    rw [restored h.first h.second]
    exact Nat.lt_of_lt_of_le (by decide) h.first.deep
  simp only [statsChecks,Bool.and_eq_true,made.fn,Option.any_some] at ok
  have valid : Calls.Nest.Valid p (waiting r x addr) := by
    simp [Calls.Nest.Valid,waiting,h.first.shape.caller,h.typed.2.2]
  have shape : Calls.shape p (startStats r x y.child).calls = true := by
    simp [Calls.shape,Calls.State.acts,startStats,Calls.boot,made.fn,ok.1.2]
  refine ⟨?_,valid,Calls.Nest.shaped _ valid shape⟩
  have run := EchoParent.openChild (s := tested r x addr)
    (w := Host.charge .listen x.answer.memory.world) (rs := Machine.tail x.answer.memory.tape)
    h.caller room ok.1.1.2 made.fn 7
  simp only [EchoParent.child,restored h.first h.second] at run
  simp only [Machine.Nest.lift,startStats,Calls.Nest.join,Calls.boot,Calls.viewsOf,Calls.loansOf,
    Calls.mutsOf,made.params,statsBudget]
  exact run

#print axioms restored
#print axioms construct
#print axioms openCall
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
