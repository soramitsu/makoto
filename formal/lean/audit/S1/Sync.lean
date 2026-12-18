import Instructions
import Stacks

/-! Core 0.2 scheduler intrinsics (03 §6.4, 04 §9.9). The operational
model retains permit, cancellation, wake and detach state. At the proof
boundary the scheduler is hidden. Every returning call can be simulated
by a fresh host reply, including calls resumed after blocking. There is
no bound on intervening steps and no guarantee that a parked task wakes. -/
namespace Makoto.S1.Sync

abbrev Id := Fin (2^64)

-- Handles are resolved at the call site. Affinity is a type-table fact
-- supplied by validation. The task value alone carries only its id.
inductive Call where
  | taskDetach (slot : Nat) (id : Id) (affine : Bool)
  | taskCancel (slot : Nat) (id : Id)
  | taskYield
  | taskPark (deadline : Id)
  | taskUnpark (id : Id)
  | taskCurrent
  | taskId (slot : Nat) (id : Id)
  | runtimeWorkers

inductive Platform where
  | linuxWindows | other

inductive Wake where
  | permit | timeout | cancelled

def wakeValue (os : Platform) (why : Wake) : Value :=
  .num .i64 (match os, why with
    | _, .permit => 0
    | .linuxWindows, .timeout => -110
    | .linuxWindows, .cancelled => -125
    | .other, .timeout => -60
    | .other, .cancelled => -89)

inductive Wait where
  | ready
  | park (deadline : Option Id)
  | sleep
  | join
  | woken (why : Wake)
  | done

structure Meta where
  wait : Wait := .ready
  permit : Bool := false
  cancelled : Bool := false
  detached : Bool := false

def cancel (m : Meta) : Meta :=
  { m with cancelled := true, wait := match m.wait with
    | .park _ | .sleep => .woken .cancelled
    | w => w }

def unpark (m : Meta) : Meta :=
  match m.wait with
  | .done => m
  | .park _ => { m with wait := .woken .permit }
  | _ => { m with permit := true }

def detach (m : Meta) : Option Meta :=
  match m.wait with
  | .done => none
  | _ => some { m with detached := true }

def finish (m : Meta) : Option Meta :=
  if m.detached then none else some { m with wait := .done }

theorem detached_reaped {m t : Meta} (live : detach m = some t) : finish t = none := by
  unfold detach at live
  split at live
  · contradiction
  · cases live
    rfl

def expire (now : Id) (m : Meta) : Meta :=
  match m.wait with
  | .park (some d) => if d ≤ now then { m with wait := .woken .timeout } else m
  | _ => m

structure Scheduler where
  platform : Platform
  now : Id
  id : Id
  current : Meta
  others : Id → Option Meta

def Scheduler.replace (w : Scheduler) (i : Id) (m : Option Meta) : Scheduler :=
  { w with others := fun j => if j = i then m else w.others j }

inductive Outcome where
  | returned (v : Value)
  | blocked
  | unknownTask

def noDeadline : Id := ⟨2^64-1, by decide⟩

-- The interpreter tests cancellation before consuming a pending permit,
-- and consumes a permit even when a finite deadline has already expired.
def run (w : Scheduler) : Call → Scheduler × Outcome
  | .taskDetach _ i _ =>
    match w.others i with
    | none => (w,.unknownTask)
    | some m => (w.replace i (detach m),.returned .unit)
  | .taskCancel _ i => (w.replace i ((w.others i).map cancel),.returned .unit)
  | .taskYield => (w,.returned .unit)
  | .taskPark d =>
    if w.current.cancelled then (w,.returned (wakeValue w.platform .cancelled))
    else if w.current.permit then
      ({w with current := {w.current with permit := false}},.returned (wakeValue w.platform .permit))
    else if d ≠ noDeadline ∧ d ≤ w.now then (w,.returned (wakeValue w.platform .timeout))
    else
      let wait := Wait.park (if d = noDeadline then none else some d)
      ({w with current := {w.current with wait}},.blocked)
  | .taskUnpark i =>
    let after := if i = w.id then {w with current := {w.current with permit := true}}
      else w.replace i ((w.others i).map unpark)
    (after,.returned .unit)
  | .taskCurrent => (w,.returned (.num .u64 w.id.val))
  | .taskId _ i => (w,.returned (.num .u64 i.val))
  | .runtimeWorkers => (w,.returned (.num .u32 1))

-- Project the intervening scheduler steps onto this suspended task.
-- Steps that leave its metadata unchanged may be omitted.
inductive Interrupts (initial : Meta) : Meta → Prop where
  | refl : Interrupts initial initial
  | cancelTask {m} : Interrupts initial m → Interrupts initial (cancel m)
  | grant {m} : Interrupts initial m → Interrupts initial (unpark m)
  | tick {m} (now : Id) : Interrupts initial m → Interrupts initial (expire now m)
  | release {m t} : Interrupts initial m → detach m = some t → Interrupts initial t

-- A delayed return must observe an actual wake reason in the suspended task.
inductive Returns (w : Scheduler) (c : Call) : Value → Prop where
  | immediate {v} (done : (run w c).2 = .returned v) : Returns w c v
  | resumed {m : Meta} {why : Wake} (waiting : (run w c).2 = .blocked)
      (steps : Interrupts (run w c).1.current m)
      (ready : m.wait = .woken why) : Returns w c (wakeValue w.platform why)

-- The active std file omits runtime_workers. Its concrete value must not
-- permit the rules-2 contract check to succeed in the absence of a declaration.
def declared : Call → Bool
  | .runtimeWorkers => false
  | _ => true

def reply : Call → Value → Prop
  | .taskPark _, v => ∃ n : Int, v = .num .i64 n ∧ ((-4095 ≤ n ∧ n ≤ -1) ∨ n = 0)
  | .taskCurrent, v | .taskId .., v => ∃ i : Id, v = .num .u64 i.val
  | .runtimeWorkers, v => ∃ i : Fin (2^32), v = .num .u32 i.val
  | _, v => v = .unit

theorem wake_spec (os : Platform) (why : Wake) (d : Id) :
    reply (.taskPark d) (wakeValue os why) := by
  cases os <;> cases why <;> exact ⟨_,rfl,by decide⟩

theorem returns_spec {w : Scheduler} {c : Call} {v : Value} (step : Returns w c v) :
    reply c v := by
  cases step with
  | immediate done =>
    cases c with
    | taskDetach =>
      rw [run] at done
      split at done <;> simp_all [reply]
    | taskPark =>
      rw [run] at done
      split at done
      · cases done; exact wake_spec ..
      · split at done
        · cases done; exact wake_spec ..
        · split at done
          · cases done; exact wake_spec ..
          · contradiction
    | taskCurrent => cases done; exact ⟨w.id,rfl⟩
    | taskId _ i => cases done; exact ⟨i,rfl⟩
    | runtimeWorkers => cases done; exact ⟨1,rfl⟩
    | _ => cases done; rfl
  | resumed waiting _ _ =>
    cases c with
    | taskPark => exact wake_spec ..
    | taskDetach => rw [run] at waiting; split at waiting <;> contradiction
    | _ => contradiction

-- As with join, the handle table is a separate premise from local typing.
-- Unknown integer targets are valid inputs to task_unpark.
def handles (w : Scheduler) : Call → Prop
  | .taskDetach _ i _ | .taskCancel _ i | .taskId _ i => (w.others i).isSome = true
  | _ => True

theorem cases_of_run (w : Scheduler) (c : Call) (ok : handles w c) :
    (∃ v, (run w c).2 = .returned v ∧ reply c v) ∨
      (∃ d, c = .taskPark d ∧ (run w c).2 = .blocked) := by
  cases h : (run w c).2 with
  | returned v => exact .inl ⟨v,rfl,returns_spec (.immediate h)⟩
  | blocked =>
    cases c with
    | taskPark d => exact .inr ⟨d,rfl,rfl⟩
    | taskDetach => rw [run] at h; split at h <;> contradiction
    | _ => contradiction
  | unknownTask =>
    cases c with
    | taskDetach =>
      rw [run] at h
      split at h <;> simp_all [handles]
    | taskPark =>
      rw [run] at h
      repeat' first | contradiction | split at h
    | _ => contradiction

theorem reply_exists (c : Call) : ∃ v, reply c v := by
  cases c with
  | taskPark => exact ⟨_,wake_spec .linuxWindows .permit _⟩
  | taskCurrent | taskId | runtimeWorkers => exact ⟨_,0,rfl⟩
  | _ => exact ⟨.unit,rfl⟩

def inputs (s : Frame) : Call → Prop
  | .taskDetach i j affine => s i = some (.task j.val) ∧ affine = true
  | .taskCancel i j | .taskId i j => s i = some (.task j.val)
  | _ => True

def consumed : Call → Option Nat
  | .taskDetach i .. => some i
  | _ => none

def update (s : Frame) (c : Call) (dst : Option Nat) (v : Value) : Frame :=
  let t := match consumed c with
    | some i => setSlot s i none
    | none => s
  match dst with
  | none => t
  | some i => setSlot t i (some v)

theorem frame (s : Frame) (c : Call) (dst : Option Nat) (v : Value) (j : Nat)
    (other : dst ≠ some j) (retained : consumed c ≠ some j) : update s c dst v j = s j := by
  unfold update
  cases h : consumed c <;> cases dst <;> simp_all [setSlot, Ne.symm]

theorem consumes (s : Frame) (i : Nat) (j : Id) (dst : Option Nat) (v : Value)
    (other : dst ≠ some i) : update s (.taskDetach i j true) dst v i = none := by
  cases dst <;> simp_all [update, consumed, setSlot, Ne.symm]

def operation (c : Call) (dst : Option Nat) : Op Frame where
  domain s := declared c = true ∧ inputs s c ∧ ∀ i, dst = some i →
    s i = none ∨ ∃ old, s i = some old ∧ old.allowed .copy = true
  run s r := ∃ v, reply c v ∧ r = .ok (update s c dst v)
  post s t := ∃ v, reply c v ∧ t = update s c dst v
  valid := by
    intro s _
    obtain ⟨v,ok⟩ := reply_exists c
    exact ⟨⟨_,v,ok,rfl⟩, fun _ ⟨x,h,e⟩ => ⟨_,e,x,h,rfl⟩⟩

def issue (s : Frame) (c : Call) (dst : Option Nat) : Tasks.Action Frame Value Fault :=
  .host (reply c) (update s c dst)

theorem allowed (p : Program Frame Value) (d : Stacks.Driver Frame Value)
    (s : Frame) (c : Call) (dst : Option Nat) :
    Stacks.allowed p d (operation c dst) s (issue s c dst) :=
  ⟨reply_exists c, fun v ok => ⟨v,ok,rfl⟩⟩

-- The observation forgets scheduler metadata and the unreachable results
-- of detached workers. Shared cells and all other task frames are untouched.
theorem simulate [DecidableEq Value] (p : Program Frame Value) (d : Stacks.Driver Frame Value)
    (s : Frame) (dst : Option Nat) (k : Stacks.Kont Frame Value)
    (r : Tasks.Pool (Stacks.Stack Frame Value) Value) (tag : Tasks.Tag)
    {w : Scheduler} {c : Call} {v : Value} (step : Returns w c v) :
    Tasks.Fire (Stacks.machine p d) r w.id.val tag (Stacks.request p k (issue s c dst))
      (.running (r.resume w.id.val tag (Stacks.resume k (update s c dst v)))) :=
  .host (x := v) (returns_spec step)

theorem scheduled [DecidableEq Value] (p : Program Frame Value) (d : Stacks.Driver Frame Value)
    (s : Frame) (dst : Option Nat) (k : Stacks.Kont Frame Value)
    (r : Tasks.Pool (Stacks.Stack Frame Value) Value) (tag : Tasks.Tag)
    {w : Scheduler} {c : Call} {v : Value} (step : Returns w c v)
    (adapter : d.issue (operation c dst) s = issue s c dst)
    (live : r.tasks.read w.id.val = some (.live tag (.go s (.act (operation c dst)) k))) :
    Tasks.Step (Stacks.machine p d) (.running r)
      (.running (r.resume w.id.val tag (Stacks.resume k (update s c dst v)))) := by
  apply Tasks.Step.schedule live
  change Tasks.Fire _ _ _ _ (Stacks.request p k (d.issue (operation c dst) s)) _
  rw [adapter]
  exact simulate p d s dst k r tag step

-- The obligation is universal over independent contract replies, including
-- errors the current interpreter platform never produces.
theorem forward (p : Program Frame Value) (caller : Nat × Frame)
    (s : Frame) (c : Call) (dst : Option Nat) (q : Post Frame Value) :
    Forward.establishes (Forward.emit p caller (.act (operation c dst))) q s ↔
      (operation c dst).domain s ∧ ∀ v, reply c v → q (update s c dst v) .next := by
  rw [Forward.exact_wp, wp]
  constructor
  · exact fun h => ⟨h.1,fun v ok => h.2 _ ⟨v,ok,rfl⟩⟩
  · rintro ⟨dom,h⟩
    exact ⟨dom, fun _ ⟨v,ok,eq⟩ => eq.symm ▸ h v ok⟩

theorem workers_rejected (p : Program Frame Value) (caller : Nat × Frame)
    (s : Frame) (q : Post Frame Value) :
    ¬ Forward.establishes (Forward.emit p caller (.act (operation .runtimeWorkers none))) q s :=
  fun ok => Bool.false_ne_true ((forward ..).mp ok).1.1

theorem linear_rejected (s : Frame) (i : Nat) (j : Id) :
    ¬ (operation (.taskDetach i j false) none).domain s :=
  fun h => Bool.false_ne_true h.2.1.2

-- The current task's actual identity is stable. Its contract, however,
-- does not establish an equality between successive call results.
theorem fresh (p : Program Frame Value) (caller : Nat × Frame) :
    ¬ Forward.establishes (Forward.emit p caller
        (.seq (.act (operation .taskCurrent (some 0))) (.act (operation .taskCurrent (some 1)))))
      (fun t _ => t 0 = t 1) (fun _ => none) := by
  rw [Forward.exact_wp, wp, wp]
  intro h
  have second := h.2 _ ⟨.num .u64 1, ⟨1,rfl⟩,rfl⟩
  rw [thenPost, wp] at second
  have eq := second.2 _ ⟨.num .u64 2, ⟨2,rfl⟩,rfl⟩
  change some (Value.num .u64 1) = some (Value.num .u64 2) at eq
  cases eq

theorem park_can_fail (p : Program Frame Value) (caller : Nat × Frame) :
    ¬ Forward.establishes (Forward.emit p caller
      (.act (operation (.taskPark noDeadline) (some 0))))
      (fun t _ => t 0 = some (.num .i64 0)) (fun _ => none) := by
  rw [forward]
  intro h
  have eq := h.2 (.num .i64 (-4095)) ⟨-4095,rfl,by decide⟩
  change some (Value.num .i64 (-4095)) = some (Value.num .i64 0) at eq
  cases eq

private def idle : Scheduler := ⟨.linuxWindows, 0, 1, {}, fun _ => none⟩

theorem cancellation : Returns idle (.taskPark noDeadline) (.num .i64 (-125)) :=
  .resumed (why := .cancelled) rfl (.cancelTask .refl) rfl

example : Returns idle (.taskPark 20) (.num .i64 (-110)) :=
  .resumed (why := .timeout) rfl (.tick 20 .refl) rfl

example : Returns idle (.taskPark 20) (.num .i64 0) :=
  .resumed (why := .permit) rfl (.grant .refl) rfl

example : run (run idle (.taskUnpark 1)).1 (.taskPark 0) =
    (idle,.returned (.num .i64 0)) := by rfl

example : (run {idle with current := {permit := true, cancelled := true}} (.taskPark 0)).2 =
    .returned (.num .i64 (-125)) := by rfl

example : ¬ reply (.taskPark 0) (.num .i64 (-4096)) := by
  rintro ⟨n,e,h⟩
  cases e
  omega

end Makoto.S1.Sync
