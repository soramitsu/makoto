import HostCellRelaySocketTurns

/-! Every worker-only trace has one longest successful prefix. The
    next turn is either absent after return, or the actual scheduler
    fault at a live worker. Neither case assumes a successful service
    call or equates an arbitrary replay failure with a timeout. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table generic)
open Constructor.Entry.Transcript (agrees later unused)
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192


open SharedHeap.Schedule
open Owners (pair forkedTable baseTable)
open Schedule (left book mixed Payloads)
open Continuous.Rounds (trace next)
variable {p : Schema.Program} {s : Mutex.Chain} {f g : Func} {q u v z w child : Start}
    {xs : List Nat} {n : Nat} {o : Heap.Oracle} {rs : Race.Tape}
    {k : List (Raw.Frame Raw.Window)} {name : Nat → Nat} {b : Raw.Budget}
    {a r t : Table} {out : Choices.State}

theorem Operating.maximum (h : Operating p f k name b a) :
    ∃ n t, trace p b n a = some t ∧ next p b t = none := by
  suffices ∀ bound, ∀ u : Table, Operating p f k name b u → left b u ≤ bound →
      ∃ n t, trace p b n u = some t ∧ next p b t = none from
    this (left b a) a h (Nat.le_refl _)
  intro bound
  induction bound with
  | zero =>
    intro u _ low
    refine ⟨0,u,rfl,?_⟩
    cases go : next p b u with
    | none => rfl
    | some t => have lt := Schedule.decreases go; omega
  | succ bound ih =>
    intro u inv low
    cases go : next p b u with
    | none => exact ⟨0,u,rfl,go⟩
    | some t =>
      have lt := Schedule.decreases go
      obtain ⟨n,last,ran,endAt⟩ := ih t (inv.after go).1 (by omega)
      exact ⟨n+1,last,by rw [trace,go,Option.bind_some,ran],endAt⟩

theorem Operating.follow (h : Operating p f k name b a)
    (ok : trace p b n a = some t) (out : Choices.State) :
    Continuous.Rounds.Selected (mixed p b) (n+1) a out ↔
      Choices.Chosen (mixed p b) t 2 out := by
  induction n generalizing a with
  | zero => cases ok; rfl
  | succ n ih =>
    rw [trace] at ok
    obtain ⟨u,go,tail⟩ := Option.bind_eq_some_iff.mp ok
    have same := ih (h.after go).1 tail
    constructor
    · rintro ⟨v,chosen,rest⟩
      cases Option.some.inj ((h.chosen.mp chosen).symm.trans go)
      exact same.mp rest
    intro move
    exact ⟨u,h.chosen.mpr go,same.mpr move⟩

def Stop (p : Schema.Program) (b : Raw.Budget) (a : Table) (n : Nat) (t : Table) : Prop :=
  (t.tasks.read 2 = some (.done 14 Raw.Full.unit) ∧
    ∀ out, ¬ Continuous.Rounds.Selected (mixed p b) (n+1) a out) ∨
  (Schedule.Refused p b t ∧ ∀ out,
    Continuous.Rounds.Selected (mixed p b) (n+1) a out ↔ out = .fault .invalid)

theorem Operating.classified (h : Operating p f k name b a)
    (ok : trace p b n a = some t) (stop : next p b t = none) : Stop p b a n t := by
  have there := (h.ran ok).1
  rcases there.current with ⟨w,live,ready⟩|⟨done,_⟩
  · exact .inr ⟨⟨⟨w,live⟩,stop⟩,fun out =>
      (h.follow ok out).trans (there.payloads.refused ready live stop out)⟩
  refine .inl ⟨done,?_⟩
  intro out chosen
  obtain ⟨_,_,read,_⟩ := (h.follow ok out).mp chosen
  cases Option.some.inj (read.symm.trans done)

theorem Operating.longest (h : Operating p f k name b a) :
    ∃ n t, trace p b n a = some t ∧ next p b t = none ∧ n + left b t ≤ left b a ∧
      Operating p f k name b t ∧ Stop p b a n t ∧
      ∀ i, (∃ v, Continuous.Rounds.Selected (mixed p b) i a (.running v)) ↔ i ≤ n := by
  obtain ⟨n,t,ok,stop⟩ := h.maximum
  obtain ⟨current,bound,_⟩ := h.ran ok
  refine ⟨n,t,ok,stop,bound,current,h.classified ok stop,?_⟩
  intro i
  constructor
  · rintro ⟨v,act⟩
    by_cases high : i ≤ n
    · exact high
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ i by omega)
    have hit := h.selected.mp act
    rw [Continuous.Rounds.append,Continuous.Rounds.append,ok,Option.bind_some,
      trace,stop] at hit
    contradiction
  intro low
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le low
  rw [Continuous.Rounds.append] at ok
  obtain ⟨v,seen,_⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨v,h.selected.mpr seen⟩

#print axioms Operating.maximum
#print axioms Operating.follow
#print axioms Operating.classified
#print axioms Operating.longest
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
