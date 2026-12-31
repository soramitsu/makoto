import HostTypedDurationTransport
import HostTypedExitDrivers
import HostTaskSegmentAnswers

/-! A parked listener can receive a wake or a cancellation. Keep
    both successors even when their continuations agree. Reuse
    the ordinary allocation and lock alternatives unchanged. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept Mutex.Accept.Continuous
namespace Deadlines
open Makoto.S1.Cooperative.Network
open Passage.Frontier
open HostReserve.VC (actual)
variable {p : Schema.Program} {worker caller : Raw.Budget}
    {level minimum slice : Nat} {m : Mutex.Machine} {o : Heap.Oracle}
    {obs : Machine.Obs} {x : Node obs} {pick : Profiles.Policy}
    {a : HostReserve.VC.Input} {bs : List UInt8} {ids : List Nat} {fid : Nat}
    {drivers : Coverage.Drivers} {test : Raw.Full.Value → Prop}

open Tasks.Selection.Terminal
open Listener.Positive (codes)
variable {q : Mutex.Start} {a₀ : Mutex.Act} {r : Mutex.Table}

def Sources (p : Schema.Program) (worker : Raw.Budget) (q : Mutex.Start) : Mutex.Act → Prop
  | .host reply _ => reply = Interrupt.Reply
  | act => Rounds.Origin p worker q act

theorem origins (law : Signal.Origins p worker m) :
    Sources p worker q ((Interrupt.driver p level minimum slice worker m).dispatch q) := by
  simp only [Interrupt.driver,Interrupt.action]
  split
  · unfold Interrupt.receive Interrupt.checked
    split <;> first | rfl | trivial
  unfold Signal.action
  split
  · split <;> trivial
  have h := law q
  generalize m.dispatch q = act at h ⊢
  cases act <;> first | exact h | contradiction

def replies (m : Mutex.Machine) (p : Schema.Program) (worker : Raw.Budget) :
    Search.Answers Mutex.Start Raw.Full.Value Raw.Full.Fault :=
  { Listener.Segments.answers p worker with
    host := fun q =>
      match m.dispatch q with
      | .host _ k => some [k codes.ok,k codes.cancelled]
      | _ => none }

theorem precise (law : ∀ q, Sources p worker q (m.dispatch q)) :
    Search.Exact m (replies m p worker) := by
  constructor
  · intro q accepts k xs dispatched found y
    have h := law q
    rw [dispatched] at h
    change accepts = Interrupt.Reply at h
    subst accepts
    simp only [replies,dispatched,Option.some.injEq] at found
    subst xs
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨_,.inl rfl,rfl⟩
      · exact ⟨_,.inr rfl,rfl⟩
    rintro ⟨v,ok,rfl⟩
    rcases ok with rfl|rfl
    · exact .inl rfl
    exact .inr rfl
  intro q j tag call old xs issued found result
  have h := law q
  rw [issued] at h
  obtain ⟨n,d,inspected,rfl,rfl,rfl,plan⟩ := h
  simp only [replies,Listener.Segments.answers,plan,inspected,Option.bind_eq_bind,
    Option.bind_some,Option.pure_def,Option.some.injEq] at found
  subst xs
  rw [List.mem_singleton]
  constructor
  · intro same
    exact ⟨fun _ => false,same.symm⟩
  rintro ⟨_,same⟩
  exact Eq.symm same

theorem supported (law : ∀ q, Sources p worker q (m.dispatch q)) :
    Search.Supports m (replies m p worker) r := by
  intro i tag q _
  have h := law q
  generalize eq : m.dispatch q = act at h ⊢
  cases act <;> try exact ⟨_,rfl⟩
  case host => simp [Search.alternatives,replies,eq]
  obtain ⟨n,d,inspected,rfl,rfl,rfl,plan⟩ := h
  rw [Search.alternatives]
  split
  · exact ⟨_,rfl⟩
  simp [replies,Listener.Segments.answers,plan,inspected]

#print axioms origins
#print axioms precise
#print axioms supported
end Deadlines
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
