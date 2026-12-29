import HostCellRelayEntry
import HostCellEntryStreams

/-! Before the first nondeterministic choice, a staged run cannot
    acquire an extra task. Any enabled spawn has a refusal alternative.
    If the next state is forced, it must agree with that alternative. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Origin
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table)
open Constructor Constructor.Entry
open HostReserve.VC.Package.Echo.Parent (emptyObs inputsAt)
open Nested.After.Minimum
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

abbrev Point := Constructor.Entry.State emptyObs
abbrev flow := Constructor.Entry.run

def Empty : Choices.State → Prop
  | .running a => ∀ i, i ≠ 1 → a.tasks.read i = none
  | _ => True

def Alone (x : Point) : Prop :=
  match x.2 with
  | .jobs t => Empty t
  | _ => True

variable {m : Mutex.Machine} {a : Table} {q : Start} {i tag n k : Nat} {act : Mutex.Act}
    {r u : Choices.State} {p : Schema.Program} {f : Func} {o : Heap.Oracle} {tape : Race.Tape}
    {x y z : Point}

theorem alternative (solo : Empty (.running a)) (slot : a.tasks.read i = some (.live tag q))
    (fire : Tasks.Fire m a i tag act r) : ∃ u, Tasks.Fire m a i tag act u ∧ Empty u := by
  have main : i = 1 := by
    by_cases eq : i = 1
    · exact eq
    rw [solo i eq] at slot
    contradiction
  subst i
  change ∀ i, i ≠ 1 → a.tasks.read i = none at solo
  cases fire with
  | next => exact ⟨_,.next,fun j ne => by simp [Tasks.Pool.resume,Tasks.Table.put,ne,solo j ne]⟩
  | host ok => exact ⟨_,.host ok,fun j ne => by simp [Tasks.Pool.resume,Tasks.Table.put,ne,solo j ne]⟩
  | fault => exact ⟨_,.fault,trivial⟩
  | exit main => exact ⟨_,.exit main,trivial⟩
  | finish worker => exact False.elim (worker rfl)
  | spawnNo | spawnYes =>
    exact ⟨_,.spawnNo,fun j ne => by simp [Tasks.Pool.resume,Tasks.Table.put,ne,solo j ne]⟩
  | join done =>
    exact ⟨_,.join done,fun j ne => by simp [Tasks.Pool.resume,Tasks.Table.put,ne,solo j ne]⟩
  | newCell =>
    exact ⟨_,.newCell,fun j ne => by simp [Tasks.Pool.resume,Tasks.Table.put,ne,solo j ne]⟩
  | intoInner found =>
    exact ⟨_,.intoInner found,fun j ne => by
      simp [Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.put,ne,solo j ne]⟩
  | withLock found ran =>
    exact ⟨_,.withLock found ran,fun j ne => by
      simp [Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.put,ne,solo j ne]⟩
  | lockFault found ran => exact ⟨_,.lockFault found ran,trivial⟩
  | atomic found =>
    exact ⟨_,.atomic found,fun j ne => by
      simp [Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.put,ne,solo j ne]⟩

theorem staged (solo : Alone x) (step : flow p f o m tape x y) :
    ∃ t, flow p f o m tape x t ∧ Alone t := by
  cases step with
  | @core j n c v w move =>
    refine ⟨_,.core move,?_⟩
    cases move with
    | spent => trivial
    | core =>
      unfold liftHop
      split
      · trivial
      · intro i ne
        simp [Tasks.Table.push,Tasks.Table.empty,Tasks.Table.put,ne]
      · trivial
  | setup move =>
    cases move with
    | schedule live fire =>
      obtain ⟨_,go,kept⟩ := alternative solo live fire
      exact ⟨_,.setup (.schedule live go),kept⟩
  | service move =>
    cases move with
    | schedule live fire =>
      obtain ⟨_,go,kept⟩ := alternative solo live fire
      exact ⟨_,.service (.schedule live go),kept⟩

theorem split (fixed : Joined.Fixed (flow p f o m tape) n x y)
    (solo : Alone x) (path : Joined.Path (flow p f o m tape) x k z) :
    (k < n ∧ Alone z) ∨ ∃ j, k = n+j ∧ Joined.Path (flow p f o m tape) y j z := by
  induction fixed generalizing k with
  | here => exact .inr ⟨k,by omega,path⟩
  | go only _ ih =>
    rcases path.first with ⟨rfl,rfl⟩|⟨j,t,rfl,go,rest⟩
    · exact .inl ⟨by omega,solo⟩
    obtain ⟨u,act,keep⟩ := staged solo go
    cases (only _).mp go
    cases (only _).mp act
    rcases ih keep rest with ⟨early,absent⟩|⟨k,len,after⟩
    · exact .inl ⟨by omega,absent⟩
    exact .inr ⟨k,by omega,after⟩

#print axioms alternative
#print axioms staged
#print axioms split
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Origin
