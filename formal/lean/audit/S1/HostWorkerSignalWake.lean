import HostWorkerSignalReturn
import HostTaskPositiveSleep
import HostTaskPositiveSignal

/-! A verified unpark for task one. The caller may be at any stage
    of its polling loop. A notification never consumes the scheduled
    return of the listener or a pending cancellation. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {w : Start} {c z : Config} {m : Mem}

open Listener.Positive (Meta codes)
variable {s : Sync.Scheduler} {parent next : Meta} {i : Sync.Id}

def send (p : Schema.Program) (b : Raw.Budget) (w : Start) (parent : Meta) :
    Option (Config × Mem × Meta) := do
  guard (parent.id == 1)
  let (c,m) ← posted p b w
  return (c,m,Cooperative.unpark codes parent)

theorem sent (ok : send p b w parent = some (c,m,next)) :
    Posted p b w c m ∧ parent.id = 1 ∧ next = Cooperative.unpark codes parent := by
  simp only [send,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    beq_iff_eq,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,id,_,_,run,rfl,rfl,rfl⟩ := ok
  exact ⟨issued run,id,rfl⟩

def submit (p : Schema.Program) (b : Raw.Budget) (w : Start) (s : Sync.Scheduler) :=
  (posted p b w).map fun _ => Sync.run s (.taskUnpark 1)

theorem interrupts (ok : posted p b w = some (c,m)) (worker : s.id ≠ 1) :
    ∃ t, submit p b w s = some (t,.returned .unit) ∧ t.current = s.current ∧
    t.others 1 = (s.others 1).map Sync.unpark ∧
    (∀ i, i ≠ 1 → t.others i = s.others i) ∧
    ∀ old x, s.others 1 = some x → Sync.Interrupts old x →
      ∃ y, t.others 1 = some y ∧ Sync.Interrupts old y := by
  refine ⟨s.replace 1 ((s.others 1).map Sync.unpark),?_,rfl,?_,?_,?_⟩
  · simp [submit,ok,Sync.run,Ne.symm worker]
  · simp [Sync.Scheduler.replace]
  · intro i ne
    simp [Sync.Scheduler.replace,ne]
  intro old x live prior
  exact ⟨Sync.unpark x,by simp [Sync.Scheduler.replace,live],.grant prior⟩

def view : EchoWake.Stage → Sync.Meta
  | .waiting => {wait := .park none}
  | .woken credit => {wait := .woken .permit,permit := credit}
  | .load credit | .test _ credit | .park credit | .stop credit => {permit := credit}

theorem stages (ok : posted p b w = some (c,m)) (stage : EchoWake.Stage) (n : Nat) :
    send p b w (Listener.Positive.status stage) = some (c,m,Listener.Positive.status (EchoWake.post stage)) ∧
    Sync.unpark (view stage) = view (EchoWake.post stage) ∧
    EchoWake.localFrame n (EchoWake.post stage) = EchoWake.localFrame n stage := by
  have id : (Listener.Positive.status stage).id = 1 := by cases stage <;> rfl
  obtain ⟨signal,localAt⟩ := EchoWake.advertised codes stage n
  refine ⟨?_,by cases stage <;> rfl,localAt⟩
  simp only [send,id,beq_self_eq_true,guard,if_true,pure,Option.bind_eq_bind,
    Option.bind_some,ok,Listener.Positive.status,signal]

theorem race (waiting : parent.wait = .park none) (valid : Cooperative.Clean parent)
    (sentFirst : send p b w parent = some (c,m,next)) :
    (Cooperative.cancel codes next).wake = some codes.ok ∧
    send p b w (Cooperative.cancel codes parent) =
      some (c,m,Cooperative.unpark codes (Cooperative.cancel codes parent)) ∧
    (Cooperative.unpark codes (Cooperative.cancel codes parent)).wake = some codes.cancelled ∧
    (Cooperative.unpark codes (Cooperative.cancel codes parent)).permit = true := by
  obtain ⟨_,id,rfl⟩ := sent sentFirst
  obtain ⟨first,_,second⟩ := Cooperative.wakeRace codes parent none waiting valid
  have cancel : (Cooperative.cancel codes parent).id = 1 := by
    simp [Cooperative.cancel,waiting,Cooperative.Meta.woken,id]
  refine ⟨first,?_,second⟩
  cases h : posted p b w with
  | none => simp [send,h] at sentFirst
  | some val =>
    obtain ⟨d,v⟩ := val
    simp [send,h,id,guard] at sentFirst
    simp [send,h,cancel,sentFirst,guard]


#print axioms sent
#print axioms interrupts
#print axioms stages
#print axioms race
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal
