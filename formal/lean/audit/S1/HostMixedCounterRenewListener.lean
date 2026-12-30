import HostMixedCounterRenewBudget

/-! Neither listener retry nor a worker launch can intercept these
    sites, even if the clock coincides with one of their benchmarks.
    An unfunded outer call reaches the installed service. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Renew
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept
variable {mode : OptionStep.Mode} {p : Schema.Program} {f g w : Schema.Func}
    {req service : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n k : Nat} {worker b u : Raw.Budget} {o : Heap.Oracle}
    {a : Mutex.Start} {t : Mutex.Table}

def Off (v : Mutex.Start) :=
  (place Raw.machine v.ctrl.live.stack = 18 ∨ place Raw.machine v.ctrl.live.stack = 19) ∧
    sharedCopy v = false

theorem initial (shape : Layout p r x q g w) :
    Off (start p req r x q addr y j) := by
  obtain ⟨sp,pc⟩ := shape.zero
  have ctrl : (start p req r x q addr y j).ctrl =
      counterAt (code r x q) 13 ((position r x q y).ticks+2+3) := rfl
  simp only [Off,Raw.Full.place,sharedCopy,ctrl,counterAt,Raw.machine,Raw.advance,pc,Option.map_some]
  exact ⟨.inl rfl,rfl⟩

theorem following (shape : Layout p r x q g w)
    (time : (position r x q y).ticks+2+3 < req.budget.steps) (j : Constructor.Request) :
    let a := start p req r x q addr y j
    Off (registered p req.budget a (request a) 2) := by
  obtain ⟨sp,pc⟩ := shape.take
  simp only [Off,Raw.Full.place,sharedCopy,registered,advances shape time,counterAt,
    Raw.machine,Raw.advance,pc,Option.map_some]
  exact ⟨.inr rfl,rfl⟩

theorem bypass (off : Off a) (base : Mutex.Machine) :
    (Listener.listener p level minimum slice base).dispatch a = base.dispatch a := by
  have no : Listener.sample p level a = none := by
    cases read : Listener.sample p level a with
    | none => rfl
    | some result =>
      obtain ⟨again,z,x⟩ := result
      obtain ⟨_,⟨f,_,ran⟩,_⟩ := Listener.sampled read
      unfold Listener.path at ran
      rcases off.1 with here | here <;> split at ran <;>
        simp [setupSites,List.cons_append,runPathAt,here,Option.bind_eq_some_iff,Calls.guarded] at ran
  rw [Listener.listener,Listener.original a (.inr no)]
  simp [Listener.offer,off.2]

theorem unpaid (short : b.steps ≤ a.ctrl.ticks) (d : Mutex.Machine) :
    (machine p b o d).dispatch a = d.dispatch a := by
  have none : ∀ j, caller p b a j = Option.none := by
    intro j
    simp only [caller,Nat.not_lt.mpr short,decide_false,Bool.false_and,guard,
      Bool.false_eq_true,if_false]
    cases p.fns[a.ctrl.live.fid]? <;> cases p.fns[j.fid]? <;> rfl
  have mk : make p b a = Option.none := by
    cases pc : current a <;> simp [make,pc,none]
  have wrap : wrapper p b a = Option.none := by
    cases pc : current a <;> simp [wrapper,pc,none]
  simp [machine,driver,Constructor.fallback,mk,wrap]

theorem delegated (off : Off a) (short : req.budget.steps ≤ a.ctrl.ticks) :
    let d := serving p service level minimum slice worker mode
    let input := Entry.recap service (Clock.allowedUntil minimum slice a)
    (machine p req.budget req.oracle d).dispatch a =
      (Clock.checkedMachine p input worker).dispatch a := by
  intro d _
  rw [unpaid short]
  unfold d serving
  have start : place Raw.machine a.ctrl.live.stack ≠ 25 := by
    rcases off.1 with atPC | atPC <;> omega
  have loop : place Raw.machine a.ctrl.live.stack ≠ 32 := by
    rcases off.1 with atPC | atPC <;> omega
  rw [OptionStep.routed mode (bypass off _) start loop off.2]
  rfl

#print axioms initial
#print axioms following
#print axioms bypass
#print axioms unpaid
#print axioms delegated
end Reader.Limit.Decision.FirstWrap.Counter.Renew
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
