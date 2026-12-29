import HostCellRelayAfter

/-! Match the issued history, keeping all later replies free. A
    constructor denial needs no information about the accept path.
    With two grants, fix only the observations of the ordinary route. -/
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

theorem allowed {xs : Transcript.Log} (matchLog : agrees rs xs) :
    Transcript.Allowed emptyObs xs := by
  induction xs generalizing rs with
  | nil => intro e member; contradiction
  | cons e xs ih =>
    obtain ⟨a,reply⟩ := e
    obtain ⟨first,more⟩ := matchLog
    intro item member
    rcases List.mem_cons.mp member with rfl|rest
    · rw [← first]; exact (rs 0 a).property
    exact ih more _ rest

theorem common (input : Mutex.Accept.inspect p = some (s,header,launch,z,child))
    (slot : p.fns[10]? = some f) :
    agrees (s.success grant).data.host.tape (route p f (s.success grant) header) ∧
    unused (s.success grant).data.host.tape (route p f (s.success grant) header) =
      launch.data.host.tape := by
  simp only [Mutex.Accept.inspect,Mutex.Accept.verify,Option.bind_eq_bind,
    Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq,Prod.exists] at input
  obtain ⟨_,_,_,⟨chain,_,_,_,path,rfl,rfl,rfl⟩,_,_,_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl⟩ := input
  have known := legs (q := chain.success grant) slot path
  exact ⟨known.1,known.2.1⟩

def matching (report : Transcript.Report emptyObs) (log : Transcript.Log)
    (replies : Race.Tape) : Prop :=
  agrees replies report.log ∧ agrees (unused replies report.log) log

def left (report : Transcript.Report emptyObs) (log : Transcript.Log)
    (replies : Race.Tape) := unused (unused replies report.log) log

theorem arbitrary (input : Mutex.Accept.inspect p = some (s,header,launch,z,child))
    (slot : p.fns[10]? = some f) (listener : Transcript.listen bs 1 = some (p,report))
    (tail : Race.Tape) :
    let log := route p f (s.success grant) header
    ∃ replies, matching report log replies ∧ left report log replies = tail := by
  intro log
  obtain ⟨stream,next,rest⟩ := Transcript.suffix (allowed (common input slot).1) tail
  obtain ⟨replies,first,unread⟩ := (Transcript.listener listener).2.2.2.1 stream
  exact ⟨replies,⟨first,by rw [unread]; exact next⟩,by rw [left,unread]; exact rest⟩

def Branch (p : Schema.Program) (s : Mutex.Chain) (o : Heap.Oracle)
    (f : Func) (c : Raw.Config Raw.Window) (t : Store) (replies rs : Race.Tape)
    (launch z child : Start) (accept : Post.Config) (decl : Func) (body : EchoStart.Body)
    (sp : Span) : Prop :=
  if o 0 && o 1 then
    ∃ w, Admitted p (later z rs) (later child rs) w decl body sp ∧
      w.data.host.tape = rs ∧ Runs p s o f c t replies rs launch z child w accept
  else
    ∀ m tape k x, Joined.Path (Origin.flow p f o m tape) (Origin.initial f c t o replies) k x →
      Origin.Alone x ∧ k ≤ (if o 0 then 38 else 35)

#print axioms allowed
#print axioms common
#print axioms arbitrary
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Suffix
