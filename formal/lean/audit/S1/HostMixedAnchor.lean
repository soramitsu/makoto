import HostMixedTracked
import HostTaskClockRun

/-! The two cells inherit their values from the checked constructor
    payloads. No initial counter value or preexisting mutex invariant
    is assumed. The actual unsigned value provides the initial tally. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 8192


namespace Startup.Guard
open HostReserve.VC.Package.Echo.Parent (root emptyObs inputsAt)
open Rounds
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {drivers : Drivers}
    {m base : Mutex.Machine} {r t : Mutex.Table} {b worker : Raw.Budget}
    {a : HostBox.Request emptyObs} {o : Heap.Oracle} {q : Mutex.Start} {act : Mutex.Act}

variable {s : Clock.Setup} {n : Nat} {k : Tasks.Kind} {c : Tasks.Cell Raw.Full.Value}
    {u : Mutex.Start}

theorem stored (h : Clock.install p a q n k = some (c,u)) : Constructor.Valid p c := by
  simp only [Clock.install,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at h
  obtain ⟨d,start,x,pack,_,_,rest⟩ := h
  split at rest <;> try contradiction
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at rest
  obtain ⟨_,_,rfl,rfl⟩ := rest
  obtain ⟨_,_,_,payload⟩ := (prepared start).source
  exact payload.valid

theorem unsigned {v : Raw.Full.Value} (h : Static.Has p false (.Int .U64) v) :
    ∃ n, v = Rounds.residue n := by
  cases h with
  | gap ok => contradiction
  | @number _ i ok =>
    change decide (0 ≤ i ∧ i < (2 : Int)^64) = true at ok
    obtain ⟨nonneg,bound⟩ := of_decide_eq_true ok
    refine ⟨i.toNat,?_⟩
    rw [Rounds.residue,Int.toNat_of_nonneg nonneg,Int.emod_eq_of_lt nonneg bound]
    rfl

theorem constants (h : Clock.Ready bs p a s) (ready : Package.Echo.Entrants.check p = true) :
    (∃ x y, Statistics s.table x y) ∧ ∃ k, Counter s.table k := by
  have known : StatsRefinement.recognize p 2 = some EchoLock.layout := by
    simp only [Package.Echo.Entrants.check,Bool.and_eq_true,Option.any_eq_true,
      decide_eq_true_eq] at ready
    obtain ⟨⟨_,found,rfl⟩,_⟩ := ready
    exact found
  have mu : StatsRefinement.Valid p 2 s.mu := (stored h.first).2
  have atom : Static.Has p false (.Int .U64) s.count := (stored h.second).2.2
  obtain ⟨x,y,eq,_⟩ := (StatsRefinement.valid_iff known).mp mu
  have first : s.mu = EchoLock.stats x y := eq
  obtain ⟨k,second⟩ := unsigned atom
  refine ⟨⟨x,y,?_,?_,?_⟩,⟨k,?_,?_⟩⟩
  · rw [s.cells.2.2];decide
  · rw [s.cells.1,first]
  · rw [← first];exact (EchoLock.invariant known s.mu).mpr mu
  · rw [s.cells.2.2];decide
  · rw [s.cells.2.1,second]

theorem initial (h : Clock.Ready bs p a s) (ready : Package.Echo.Entrants.check p = true) :
    Joint s.table ∧ SlotMap s.table.tasks := by
  have path := h.reached (n := 38) (Nat.le_refl _) root.budget
  have rules : Operations p root.budget (Clock.checkedMachine p (recap a 38) root.budget) :=
    operations p (recap a 38) root.budget a.oracle
  have slots := slotsFromHandoff h.start rules.slots path
  have fid : (recap a 38).fid = 10 := h.entry
  rw [fid] at path
  obtain ⟨log,observed⟩ := logExists path
  obtain ⟨stats,counter⟩ := constants h ready
  exact ⟨⟨inheritPool rules observed (firstRoster s.initial),stats,counter⟩,slots⟩

#print axioms stored
#print axioms unsigned
#print axioms constants
#print axioms initial
end Startup.Guard
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
