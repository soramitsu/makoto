/-
Transfer bounds and the staged NTFS publication protocol exercised by
scheduler.c. A successful data flush makes the complete file recoverable.
A successful directory flush orders prior changes of the two names. These
are explicit storage assumptions, not theorems about physical hardware.
-/
import Std

namespace Windows.FileIO

def address (cursor : Nat) (pos : Option Nat) : Nat := pos.getD cursor

-- Low and high DWORDs in OVERLAPPED.Offset and OffsetHigh.
theorem offset_roundtrip (cursor : Nat) (pos : Option Nat)
    (fits : address cursor pos < 2^63) :
    let x := address cursor pos
    x % 2^32 + (x / 2^32 % 2^32) * 2^32 = x := by
  dsimp
  omega

-- The API reports either a transfer count or a negative error. The
-- completion, including a short success racing cancellation, is binding.
def nextCursor (cursor : Nat) (pos : Option Nat) (result : Int) : Nat :=
  if pos.isNone && result > 0 then cursor + result.toNat else cursor

theorem stationary (cursor : Nat) (pos : Option Nat) (result : Int)
    (stop : pos.isSome ∨ result ≤ 0) :
    nextCursor cursor pos result = cursor := by
  cases pos <;> simp_all [nextCursor]

theorem sequential (cursor count : Nat) (result : Int)
    (fits : cursor + count < 2^63) (limit : result ≤ count) :
    nextCursor cursor none result = cursor + result.toNat ∧
    nextCursor cursor none result < 2^63 := by
  simp [nextCursor]
  split <;> omega

abbrev Bytes := List UInt8

structure State where
  queued : Bytes
  written : Bytes := []
  flushed : Option Bytes := none
  closed : Bool := false
  linked : Bool := false
  committed : Bool := false
  removed : Bool := false
  cleaned : Bool := false
  stopped : Bool := false

inductive Event where
  | write (count : Nat)
  | syncFile | close | link | syncDirectory | unlink | failure

-- Successful operations advance the protocol. Failed system calls stop the
-- trace. In particular, failure of a directory flush after link cannot
-- retract the name that readers can already see.
def step (s : State) (e : Event) : State :=
  if s.stopped then s else
  let stop := { s with stopped := true }
  match e with
  | .write n =>
      if s.flushed.isSome || n > s.queued.length then stop
      else { s with queued := s.queued.drop n, written := s.written ++ s.queued.take n }
  | .syncFile =>
      if s.queued.isEmpty && !s.closed then { s with flushed := some s.written } else stop
  | .close =>
      if s.flushed.isSome then { s with closed := true } else stop
  | .link =>
      if s.closed && !s.linked then { s with linked := true } else stop
  | .syncDirectory =>
      if s.linked then { s with committed := true, cleaned := s.removed } else stop
  | .unlink =>
      if s.committed && !s.removed then { s with removed := true } else stop
  | .failure => stop

def run (bytes : Bytes) (events : List Event) : State :=
  events.foldl step { queued := bytes }

structure Sound (bytes : Bytes) (s : State) : Prop where
  exactBytes : s.written ++ s.queued = bytes
  synced : s.flushed.isSome → s.flushed = some bytes ∧ s.queued = []
  closed : s.closed → s.flushed.isSome
  linked : s.linked → s.closed
  committed : s.committed → s.linked
  removed : s.removed → s.committed
  cleaned : s.cleaned → s.removed

private theorem advance {bytes : Bytes} {s : State} (h : Sound bytes s) (e : Event) :
    Sound bytes (step s e) := by
  unfold step
  split
  · exact h
  have : Sound bytes { s with stopped := true } :=
    ⟨h.exactBytes, h.synced, h.closed, h.linked, h.committed, h.removed, h.cleaned⟩
  rcases h with ⟨eq, sync, close, link, commit, remove, clean⟩
  cases e <;> simp only <;> try split
  all_goals first | assumption | (constructor <;> simp_all)

theorem invariant_all (bytes : Bytes) (events : List Event) : Sound bytes (run bytes events) := by
  suffices ∀ s, Sound bytes s → Sound bytes (events.foldl step s) by
    apply this
    constructor <;> simp
  induction events with
  | nil => exact fun _ h => h
  | cons e es ih => exact fun _ h => ih _ (advance h e)

-- A process crash alone leaves the Windows cache available.
def visible (s : State) : Option Bytes := if s.linked then some s.written else none

-- For storage recovery, the unsynced directory change may be lost.
def recover (s : State) (keepLink : Bool) : Option Bytes :=
  if s.committed || (s.linked && keepLink) then s.flushed else none

theorem publication (bytes : Bytes) (events : List Event) (keepLink : Bool) :
    let s := run bytes events
    (visible s = none ∨ visible s = some bytes) ∧
    (recover s keepLink = none ∨ recover s keepLink = some bytes) ∧
    (s.committed → recover s keepLink = some bytes) ∧
    (s.removed → recover s keepLink = some bytes) := by
  have h := invariant_all bytes events
  generalize run bytes events = s at *
  have present (link : s.linked) : s.flushed = some bytes ∧ s.written = bytes := by
    obtain ⟨flush, empty⟩ := h.synced (h.closed (h.linked link))
    exact ⟨flush, by simpa [empty] using h.exactBytes⟩
  have stable (commit : s.committed) : recover s keepLink = some bytes := by
    simp [recover, commit, (present (h.committed commit)).1]
  refine ⟨?_, ?_, stable, fun removed => stable (h.removed removed)⟩
  · unfold visible
    split
    · exact .inr (congrArg some (present ‹_›).2)
    · exact .inl rfl
  · by_cases commit : s.committed
    · exact .inr (stable commit)
    by_cases link : s.linked <;> simp_all [recover]

-- A failed operation cannot be bypassed by later successful observations.
theorem stops (s : State) (events : List Event) (h : s.stopped) :
    events.foldl step s = s := by
  induction events with
  | nil => rfl
  | cons e es ih =>
    have same : step s e = s := by simp [step, h]
    simpa [same] using ih

-- Acknowledging before syncing the directory would be unsound even
-- when the data flush succeeded. Later retries after failure must start
-- with a fresh inspection of the two names.
example :
    let s := run [65, 66] [.write 2, .syncFile, .close, .link, .failure, .syncDirectory]
    visible s = some [65, 66] ∧ recover s false = none ∧ recover s true = some [65, 66] ∧
    s.stopped = true ∧ s.committed = false := by decide +kernel

example :
    let s := run [65, 66] [.write 1, .syncFile, .close, .link, .syncDirectory]
    s.stopped = true ∧ visible s = none ∧ recover s true = none := by decide +kernel

end Windows.FileIO
