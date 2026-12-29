import HostCellRelayForks

/-! Extract every worker occurrence from the staged execution, starting
    at the function entry. Both fork replies are real steps at turn 40.
    Both orders of the next two actions reach the admitted service. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Origin
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table)
open Constructor Constructor.Entry
open HostReserve.VC.Package.Echo.Parent (emptyObs inputsAt)
open Nested.After.Minimum
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {o : Heap.Oracle} {m : Mutex.Machine}
    {tape replies : Race.Tape} {chain : Mutex.Chain} {bs : List UInt8}
    {c : Raw.Config Raw.Window} {t : Store} {x y : Point} {n k : Nat}
    {launch z child w : Start} {decl : Func} {deny accept : Post.Config}

variable {name : Nat → Nat} {handler : Choices.Service} {a r : Table}

structure Visits (p : Schema.Program) (f : Func) (o : Heap.Oracle) (m : Mutex.Machine)
    (tape : Race.Tape) (start : Point) (a : Table) (z child w : Start)
    (accept : Post.Config) : Prop where
  no : Joined.Path (flow p f o m tape) start 40 (pool (resultPool a z child false))
  yes : Joined.Path (flow p f o m tape) start 40 (pool (resultPool a z child true))
  first : Joined.Path (flow p f o m tape) start 41
    (pool ((resultPool a z child true).resume 2 14 w))
  parent : Joined.Path (flow p f o m tape) start 41
    (pool ((resultPool a z child true).resume 1 10 (Choices.held z true accept)))
  second : Joined.Path (flow p f o m tape) start 42
    (pool (((resultPool a z child true).resume 1 10 (Choices.held z true accept)).resume 2 14 w))

theorem visits {v : Start}
    (fixed : Joined.Fixed (flow p f o m tape) 39 x (pool a))
    (rows : Choices.Exhaustive (Race.system p tape o) a z child v deny accept handler)
    (first : EntryAt p (Race.system p tape o) name r 5 (resultPool a z child true) child w)
    (second : EntryAt p (Race.system p tape o) name r 4
      ((resultPool a z child true).resume 1 10 (Choices.held z true accept)) child w) :
    Visits p f o m tape x a z child w accept := by
  have no := (Choices.forkStep rows.start).mpr (.inl rfl)
  have yes := (Choices.forkStep rows.start).mpr (.inr rfl)
  have left := (Choices.firstSteps rows.granted).mpr (.inl rfl)
  obtain ⟨_,_,live,fire⟩ := (first.2.2.1 _).mpr rfl
  obtain ⟨_,_,slot,go⟩ := (second.2.2.1 _).mpr rfl
  have forked := Joined.Path.more fixed.path (.service yes)
  have parent := Joined.Path.more forked (.service left)
  exact ⟨.more fixed.path (.service no),forked,.more forked (.service (.schedule live fire)),
    parent,.more parent (.service (.schedule slot go))⟩

theorem every {v : Start}
    (fixed : Joined.Fixed (flow p f o m tape) 39 y (pool a))
    (solo : Alone y) (empty : Empty (.running a))
    (rows : Choices.Exhaustive (Race.system p tape o) a z child v deny accept handler)
    (secured : Protected p (Race.system p tape o) name 5 (resultPool a z child true))
    (path : Joined.Path (flow p f o m tape) y k x) :
    Alone x ∨ Forked p f o m tape (resultPool a z child true) name k x := by
  rcases split fixed solo path with ⟨_,absent⟩|⟨j,len,tail⟩
  · exact .inl absent
  rcases tail.first with ⟨_,rfl⟩|⟨n,t,rfl,next,after⟩
  · exact .inl empty
  cases next with
  | service go =>
    rcases (Choices.forkStep rows.start).mp go with rfl|rfl
    · exact .inl (refusal rows empty after).1
    rw [show k = 40+n by omega]
    exact continuation secured after

def StagedGrant (p : Schema.Program) (f : Func) (c : Raw.Config Raw.Window)
    (t : Store) (o : Heap.Oracle) (replies : Race.Tape) (chain : Mutex.Chain)
    (launch z child w : Start) (accept : Post.Config) : Prop :=
  ∀ m tape,
    let a := incoming chain o launch
    let r := resultPool a z child true
    let u := r.resume 1 10 (Choices.held z true accept)
    let start := initial f c t o replies
    Visits p f o m tape start a z child w accept ∧
    ∀ name : Nat → Nat, name 1 ≠ name 2 →
      EntryAt p (Race.system p tape o) name chain.firstPool 5 r child w ∧
      EntryAt p (Race.system p tape o) name chain.firstPool 4 u child w ∧
      ∀ k x, Joined.Path (flow p f o m tape) start k x →
        Alone x ∨ Forked p f o m tape r name k x

#print axioms visits
#print axioms every
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Origin
