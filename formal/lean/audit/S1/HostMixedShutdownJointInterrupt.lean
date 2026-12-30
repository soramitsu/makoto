import HostMixedShutdownJointSource
import HostTaskPositiveSignal

/-! A task-local driver abstracts a completed park as a host reply.
    It admits both possible Windows returns at every invocation and
    requires checked continuations for both. This is an overapproximation
    for safety. It does not model a scheduler granting arbitrary wakes.
    Actual blocking and wake order remain in the joint trace. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {level minimum slice : Nat}
    {worker caller : Raw.Budget} {o : Heap.Oracle} {m : Mutex.Machine}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
variable {j u : Signal.Joint} {n added : Nat} {xs : List Nat} {ks : List Turn}

namespace Interrupt
open Offset.Alone (Safe)
variable {i tag : Nat} {yes : Bool} {v : Mutex.Start}
    {b : Raw.Budget} {s t : Mutex.Table} {z : PoolState emptyObs}

open HostReserve.VC (actual)
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
variable {req service : HostBox.Request emptyObs} {bs observer bytes : List UInt8}
    {doc : Document} {packet : Packet} {ls : List Ukehi.Line} {profile : String}
    {rows : List (List UInt8)} {pick : Profiles.Policy} {extra : Nat} {prior : Drivers}

open Listener.Positive (codes)
open Listener.Configured (time)
variable {x : Raw.Full.Value} {w r : Mutex.Start} {k : Signal.Choice} {now : Nat}

def Reply (x : Raw.Full.Value) := x = codes.ok ∨ x = codes.cancelled

theorem windows {s : Sync.Scheduler} {a : Int} (platform : s.platform = .linuxWindows)
    (returned : Sync.Returns s (.taskPark Sync.noDeadline) (.num .i64 a)) :
    Reply (number a .I64) := by
  rcases Listener.Positive.windows platform returned with h|h
  · cases h; exact .inl rfl
  cases h; exact .inr rfl

def choose (ok stopped : Mutex.Start) (x : Raw.Full.Value) :=
  if x = codes.ok then ok else stopped

def checked (f : Raw.Full.Value → Option Mutex.Start) : Mutex.Act :=
  match f codes.ok,f codes.cancelled with
  | some yes,some no => .host Reply (choose yes no)
  | _,_ => .fault .invalid

def receive (p : Schema.Program) (b : Raw.Budget) (v : Mutex.Start) :=
  checked (Listener.Positive.awake p b v)

def action (p : Schema.Program) (b worker : Raw.Budget) (v : Mutex.Start)
    (act : Mutex.Act) :=
  if (Listener.Positive.park p b v).isSome then receive p b v
  else Signal.action p worker v act

def driver (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) : Mutex.Machine :=
  {m with dispatch := fun v =>
    action p (time level minimum slice v) worker v (m.dispatch v)}

def Covers (p : Schema.Program) (b : Raw.Budget) (v : Mutex.Start) :=
  ∀ x, Reply x → ∃ w, Listener.Positive.awake p b v x = some w

theorem picked {f : Raw.Full.Value → Option Mutex.Start} (yes : f codes.ok = some w)
    (no : f codes.cancelled = some r) (reply : Reply x) :
    f x = some (choose w r x) := by
  rcases reply with rfl|rfl
  · simpa only [choose,if_true] using yes
  rw [choose,if_neg (show codes.cancelled ≠ codes.ok by decide)]
  exact no

theorem tested {f : Raw.Full.Value → Option Mutex.Start}
    (cover : ∀ x, Reply x → ∃ w, f x = some w) :
    Tasks.Fire m s i tag (checked f) z ↔
      ∃ x w, Reply x ∧ f x = some w ∧
        z = .running (s.resume i tag w) := by
  obtain ⟨w,yes⟩ := cover _ (.inl rfl)
  obtain ⟨r,no⟩ := cover _ (.inr rfl)
  rw [checked,yes,no]
  change Tasks.Fire m s i tag (.host Reply (choose w r)) z ↔ _
  constructor
  · intro fire
    cases fire with
    | host reply => exact ⟨_,_,reply,picked yes no reply,rfl⟩
  rintro ⟨x,u,reply,hit,rfl⟩
  have same := Option.some.inj (hit.symm.trans (picked yes no reply))
  rw [same]
  exact Tasks.Fire.host (x := x) reply

theorem fired (cover : Covers p b v) :
    Tasks.Fire m s i tag (receive p b v) z ↔
      ∃ x w, Reply x ∧ Listener.Positive.awake p b v x = some w ∧
        z = .running (s.resume i tag w) :=
  tested cover

theorem requested (run : Listener.Positive.awake p b v x = some w) :
    (Listener.Positive.park p b v).isSome = true := by
  obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_,park,_⟩ := Option.bind_eq_some_iff.mp run
  exact Option.isSome_iff_exists.mpr ⟨_,park⟩

#print axioms windows
#print axioms picked
#print axioms tested
#print axioms fired
#print axioms requested
end Interrupt
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
