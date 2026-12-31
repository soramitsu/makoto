import HostSettlementEcho
import HostMixedSetup

/-! The two setup denials at the original Echo entry have exact
    deadlines for all allocation oracles, including any choice of
    later replies. The driver after setup is arbitrary. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open Tasks.Selection.Terminal.Search
open HostReserve.VC (actual snapshot attach boot)
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {bs : List UInt8} {obs : Machine.Obs}
    {input : HostReserve.VC.Input} {c : Raw.Config Raw.Window} {t : Store}
    {a : HostBox.Request obs} {o : Heap.Oracle} {rs : Machine.Tape obs} {q : Node obs}
    {rest : Driver obs} {rates : Nat → Nat} {limit : Bool} {n : Nat}
    {policy : Sweep.Policy (Node obs) Raw.Full.Value} {heap : SharedHeap.State}
    {answers : Bounded.Responses obs} {test : Raw.Full.Value → Bool}

open Mutex.Accept.Choices (Forced)
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {chain : Mutex.Chain} {r : Mutex.Table} {m : Mutex.Machine}
    {x : Mutex.Accept.Choices.State} {k : Nat}

theorem shift (path : Forced m r k x) (P : Raw.Full.Value → Prop) (n : Nat) :
    Tasks.Bound.finishes m P (k+n) (.running r) ↔ Tasks.Bound.finishes m P n x := by
  induction path generalizing n with
  | start => simp
  | @step k a x prior single ih =>
    rw [Nat.succ_add,← Nat.add_succ,ih,Tasks.Bound.finishes]
    have hit := (single x).mpr rfl
    refine ⟨fun h => h.2 x hit,fun h => ⟨⟨_,hit⟩,?_⟩⟩
    intro y go
    rw [(single y).mp go]
    exact h

theorem short (path : Forced m r k x) (P : Raw.Full.Value → Prop)
    (less : n < k) : ¬ Tasks.Bound.finishes m P n (.running r) := by
  induction path generalizing n with
  | start => omega
  | @step k a x prior single ih =>
    by_cases eq : n = k
    · subst n
      have h := shift prior P 0
      exact fun done => h.mp done
    exact ih (by omega)

def turnsNeeded (o : Heap.Oracle) := if o 0 then 6 else 3

theorem deadline (ok : Entry.inspect bs = some (p,chain)) (stop : (o 0 && o 1) = false)
    (rest : Mutex.Machine) (n : Nat) (P : Raw.Full.Value → Prop) :
    Tasks.Bound.finishes (Constructor.Echo.run p o rest) P n (.running chain.firstPool) ↔
      turnsNeeded o ≤ n ∧ P (number 2 .U8) := by
  have forced : Forced (Constructor.Echo.run p o rest) chain.firstPool (turnsNeeded o)
      (.exit (number 2 .U8)) := by
    have route := ((Entry.exercised ok).2 o).2 rest
    simpa only [Mutex.terminal,stop,Bool.false_eq_true,if_false,turnsNeeded] using route
  by_cases room : turnsNeeded o ≤ n
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le room
    rw [shift forced P d,Tasks.Bound.finishes]
    exact ⟨fun h => ⟨room,h⟩,And.right⟩
  exact iff_of_false (short forced P (by omega)) (fun h => room h.1)

theorem original [Meaning] (ok : Entry.inspect bs = some (p,chain))
    (dec : Raw.decodeAll bs = some p) (hit : p.fns[10]? = some f) (none : f.ensures = [])
    (stop : (o 0 && o 1) = false) (rest : Mutex.Machine) :
    Result p (Entry.original o) f (Constructor.Echo.choices p rest) false
      (Dispatch.read bs (Entry.original o)) := by
  obtain ⟨seen,c,t,h⟩ := Transcript.Startup.opened ok dec hit o
  rw [seen]
  have done := (deadline ok stop rest (turnsNeeded o) (fun v => Denial.status v = true)).mpr
    ⟨Nat.le_refl _,by simp [Denial.status]⟩
  have promises : Bounded.SoundResult p f (Entry.original o) Denial.status := by
    intro v _ store clause mem
    rw [none] at mem
    contradiction
  apply completed
  exact complete h promises (rest := Constructor.Echo.choices p rest) done (allowance h _)

#print axioms shift
#print axioms short
#print axioms deadline
#print axioms original
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected
