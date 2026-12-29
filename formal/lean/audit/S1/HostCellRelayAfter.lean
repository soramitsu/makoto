import HostCellRelayArrival

/-! After matching only the observations needed to reach the fork,
    the worker and parent have the same ownership guarantees and
    time bounds as in the original run. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Suffix
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table generic)
open Constructor Constructor.Entry
open Constructor.Entry.Transcript (agrees unused later)
open HostReserve.VC.Package.Echo.Parent (emptyObs inputsAt grant root)
open Nested.After.Minimum
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {s : Mutex.Chain} {header launch z child w : Start} {o : Heap.Oracle}
    {tape : Race.Tape}
variable {decl : Func} {deny accept : Post.Config} {body : EchoStart.Body} {sp : Span}
    {bs : List UInt8}

variable {p : Schema.Program} {f : Func} {rs : Race.Tape}
variable {c : Raw.Config Raw.Window} {t : Store} {report : Transcript.Report emptyObs}
    {machine : Mutex.Machine} {replies : Race.Tape}

open Origin (flow pool)

def Runs (p : Schema.Program) (s : Mutex.Chain) (o : Heap.Oracle)
    (f : Func) (c : Raw.Config Raw.Window) (t : Store) (replies rs : Race.Tape)
    (launch z child w : Start) (accept : Post.Config) : Prop :=
  ∀ machine tape,
    let sys := Race.system p tape o
    let a := arrived s o launch rs
    let r := grantedPool s o launch z child rs
    let u := r.resume 1 10 (Choices.held (later z rs) true accept)
    let start := Origin.initial f c t o replies
    Joined.Finishes (flow p f o machine tape) (destination o) (32 + Race.turns o) start ∧
    Origin.Visits p f o machine tape start a (later z rs) (later child rs) w accept ∧
    ∀ name : Nat → Nat, name 1 ≠ name 2 →
      EntryAt p sys name a 5 r (later child rs) w ∧ EntryAt p sys name a 4 u (later child rs) w ∧
      ∀ k x, Joined.Path (flow p f o machine tape) start k x →
        Origin.Alone x ∨ Origin.Forked p f o machine tape r name k x

theorem runs [Meaning] (dec : Decision.inspect bs = some (p,s))
    (verified : Prefix.verified p = true) (h : Scheduled p o s header launch z child)
    (checked : Decision.Checked p s launch z child decl deny accept)
    (admitted : Admitted p (later z rs) (later child rs) w decl body sp)
    (grants : (o 0 && o 1) = true)
    (openings : ∀ m tape, Joined.Fixed (flow p f o m tape) 39 (Origin.initial f c t o replies)
      (pool (arrived s o launch rs))) :
    Runs p s o f c t replies rs launch z child w accept := by
  intro m tape sys a r u start
  have first := openings m tape
  have ends := bound dec verified h checked admitted tape
  have route := rows h checked admitted tape
  have yes : Tasks.Step sys (.running a) (.running r) := (Choices.forkStep route.start).mpr (.inr rfl)
  have next : Tasks.Step sys (.running r) (.running u) :=
    (Choices.firstSteps route.granted).mpr (.inl rfl)
  have left := (Race.shorter ends yes).2
  have right := (Race.shorter left next).2
  have entries (name : Nat → Nat) (different : name 1 ≠ name 2) :
      EntryAt p sys name a 5 r (later child rs) w ∧ EntryAt p sys name a 4 u (later child rs) w := by
    have current := station dec verified h checked admitted tape name different
    have action := admitted.action h.childCursor o tape
    refine ⟨entryAt different (.step .refl yes) current left rfl action,?_⟩
    rcases current.moves next with bad|⟨_,eq,after,_⟩
    · contradiction
    cases eq
    exact entryAt different (.step (.step .refl yes) next) after right rfl action
  have witness := entries id (by decide)
  refine ⟨?_,Origin.visits first route witness.1 witness.2,?_⟩
  · obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp grants
    simp only [destination,Decision.verdict,Race.turns,one,two,Bool.and_self,ite_true]
    exact first.finish (serviceTail (Joined.onLimit ends))
  intro name different
  obtain ⟨before,after⟩ := entries name different
  exact ⟨before,after,fun _ _ => Origin.every first (by trivial)
    Choices.incomingOnly.2 route before.2.2.2.2⟩

#print axioms runs
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Suffix
