import HeaderDisjoint

/-!
Merge the inline stores with the events and bucket transfers in a single
memory. The ordinal of a store counts preceding non-header actions only.
Ties preserve the observed order, e.g. installing capacity then pointer.
The order check is separate from the frame proof, since unrelated writes
can commute even when their timestamps are wrong.
-/
namespace NativeProof.HeaderMerge
open Arena (Event)
open TransferBytes (Memory Holds)
open TransferRange (Sample)
open TransferPhysical (release change)
open HeaderDisjoint (overlay EventSafe TransferSafe)

abbrev Timed := Nat × (Nat × Nat)

inductive Action where
  | event (e : Event)
  | transfer (a : Sample)

inductive Step where
  | action (a : Action)
  | write (w : Nat × Nat)

def schedule (clock : Nat) (es : List Event) : List Sample → List Action
  | [] => es.map Action.event
  | a :: rest =>
    (es.take (a.tick-clock)).map Action.event ++
      Action.transfer a :: schedule a.tick (es.drop (a.tick-clock)) rest

private def merge (cursor : Nat) : List Timed → List Action → List Step
  | [], base => base.map Step.action
  | w :: xs, base =>
    (base.take (w.1-cursor)).map Step.action ++
      Step.write w.2 :: merge w.1 xs (base.drop (w.1-cursor))

def inject (xs : List Timed) (base : List Action) : List Step := merge 0 xs base

def stamps (cursor : Nat) : List Step → List Timed
  | [] => []
  | .action _ :: rest => stamps (cursor+1) rest
  | .write w :: rest => (cursor,w) :: stamps cursor rest

abbrev Ordered (n : Nat) (xs : List Timed) :=
  xs.Pairwise (fun x y => x.1 ≤ y.1) ∧ ∀ x ∈ xs, x.1 ≤ n

variable {table : Nat} {es : List Event} {data : List Sample} {xs : List Timed}

theorem size (clock : Nat) (es : List Event) (data : List Sample) :
    (schedule clock es data).length = es.length + data.length := by
  induction data generalizing clock es with
  | nil => simp [schedule]
  | cons a data ih =>
    simp only [schedule, List.length_append, List.length_map, List.length_take,
      List.length_cons, ih, List.length_drop]
    omega

private theorem lengthMerge (cursor : Nat) (xs : List Timed) (base : List Action) :
    (merge cursor xs base).length = base.length + xs.length := by
  induction xs generalizing cursor base with
  | nil => simp [merge]
  | cons w xs ih =>
    simp only [merge, List.length_append, List.length_map, List.length_take,
      List.length_cons, ih, List.length_drop]
    omega

theorem count (es : List Event) (data : List Sample) (xs : List Timed) :
    (inject xs (schedule 0 es data)).length = es.length + data.length + xs.length := by
  rw [inject, lengthMerge, size]

private theorem skip (cursor : Nat) (base : List Action) (rest : List Step) :
    stamps cursor (base.map Step.action ++ rest) = stamps (cursor+base.length) rest := by
  induction base generalizing cursor with
  | nil => simp
  | cons a base ih =>
    rw [List.map_cons, List.cons_append, stamps, ih, List.length_cons,
      show cursor+1+base.length = cursor+(base.length+1) by omega]

private theorem exactTime (cursor : Nat) (base : List Action)
    (lo : ∀ x ∈ xs, cursor ≤ x.1) (sorted : Ordered (cursor + base.length) xs) :
    stamps cursor (merge cursor xs base) = xs := by
  induction xs generalizing cursor base with
  | nil => simpa [merge, stamps] using skip cursor base []
  | cons w xs ih =>
    obtain ⟨order, top⟩ := sorted
    obtain ⟨next, later⟩ := List.pairwise_cons.mp order
    have start := lo w (List.mem_cons_self ..)
    have stop := top w (List.mem_cons_self ..)
    have remain : w.1 + (base.drop (w.1-cursor)).length = cursor + base.length := by
      rw [List.length_drop]
      omega
    rw [merge, skip, List.length_take_of_le (by omega),
      show cursor + (w.1-cursor) = w.1 by omega, stamps, ih w.1 _ next]
    rw [remain]
    exact ⟨later, fun x h => top x (List.mem_cons_of_mem _ h)⟩

theorem chronology (order : Ordered (es.length + data.length) xs) :
    stamps 0 (inject xs (schedule 0 es data)) = xs := by
  apply exactTime 0 _ (fun _ _ => Nat.zero_le _)
  rwa [Nat.zero_add, size]

def actions : List Step → List Action
  | [] => []
  | .action a :: tail => a :: actions tail
  | .write _ :: tail => actions tail

def writes : List Step → List (Nat × Nat)
  | [] => []
  | .action _ :: tail => writes tail
  | .write w :: tail => w :: writes tail

private theorem preceding (base : List Action) (rest : List Step) :
    actions (base.map Step.action ++ rest) = base ++ actions rest ∧
    writes (base.map Step.action ++ rest) = writes rest := by
  induction base with
  | nil => simp
  | cons a base ih => simp only [List.map_cons, List.cons_append, actions, writes, ih.1, ih.2, and_self]

private theorem project (cursor : Nat) (xs : List Timed) (base : List Action) :
    actions (merge cursor xs base) = base ∧ writes (merge cursor xs base) = xs.map Prod.snd := by
  induction xs generalizing cursor base with
  | nil => simpa [actions, writes, merge] using preceding base []
  | cons w xs ih =>
    have tail := ih w.1 (base.drop (w.1-cursor))
    rw [merge, (preceding ..).1, (preceding ..).2, actions, writes, tail.1, tail.2,
      List.take_append_drop, List.map_cons]
    exact ⟨rfl, rfl⟩

theorem projections (xs : List Timed) (base : List Action) :
    actions (inject xs base) = base ∧ writes (inject xs base) = xs.map Prod.snd :=
  project 0 xs base

def perform (m : Memory) : Action → Memory
  | .event e => release m e
  | .transfer a => change m a

def execute (m : Memory) : Step → Memory
  | .action a => perform m a
  | .write w => HeaderWords.store m w.1 w.2

def batch (m : Memory) (es : List Event) (data : List Sample) (xs : List Timed) : Memory :=
  (inject xs (schedule 0 es data)).foldl execute m

def Safe (table : Nat) : Action → Prop
  | .event e => EventSafe table e
  | .transfer a => TransferSafe table a

theorem safe (clock : Nat) (events : ∀ e ∈ es, EventSafe table e)
    (moves : ∀ a ∈ data, TransferSafe table a) :
    ∀ b ∈ schedule clock es data, Safe table b := by
  induction data generalizing clock es with
  | nil =>
    intro b mem
    rw [schedule, List.mem_map] at mem
    obtain ⟨e, present, rfl⟩ := mem
    exact events _ present
  | cons a data ih =>
    intro b mem
    rw [schedule, List.mem_append, List.mem_cons] at mem
    rcases mem with seen | rfl | later
    · obtain ⟨e, present, rfl⟩ := List.mem_map.mp seen
      exact events _ (List.mem_of_mem_take present)
    · exact moves a (List.mem_cons_self ..)
    · exact ih a.tick (fun _ h => events _ (List.mem_of_mem_drop h))
        (fun _ h => moves _ (List.mem_cons_of_mem _ h)) b later

theorem scheduled (heap : Memory) (clock : Nat) (es : List Event) (data : List Sample) :
    (schedule clock es data).foldl perform heap = TransferPhysical.batch heap clock es data := by
  induction data generalizing heap clock es with
  | nil =>
    rw [schedule, List.foldl_map]
    rfl
  | cons a data ih =>
    rw [schedule, List.foldl_append, List.foldl_map, List.foldl_cons, ih]
    rfl

private theorem framed (hdr heap : Memory) {a : Action} (ok : Safe table a) :
    perform (overlay table hdr heap) a = overlay table hdr (perform heap a) := by
  cases a with
  | event e => exact HeaderDisjoint.overlay_release hdr heap ok
  | transfer a => exact HeaderDisjoint.overlay_change hdr heap ok

theorem split (hdr heap : Memory) {steps : List Step}
    (allowed : ∀ a ∈ actions steps, Safe table a)
    (bounded : ∀ w ∈ writes steps, table ≤ w.1 ∧ w.1+8 ≤ table+96) :
    steps.foldl execute (overlay table hdr heap) =
      overlay table (HeaderWords.run hdr (writes steps)) ((actions steps).foldl perform heap) := by
  induction steps generalizing hdr heap with
  | nil => rfl
  | cons step steps ih =>
    cases step with
    | action a =>
      rw [actions] at allowed
      rw [List.foldl_cons, execute, framed hdr heap (allowed a (List.mem_cons_self ..))]
      exact ih hdr (perform heap a) (fun _ h => allowed _ (List.mem_cons_of_mem _ h)) bounded
    | write w =>
      rw [writes] at bounded
      obtain ⟨lo, hi⟩ := bounded w (List.mem_cons_self ..)
      rw [List.foldl_cons, execute, HeaderDisjoint.overlay_store hdr heap lo hi]
      exact ih (HeaderWords.store hdr w.1 w.2) heap allowed
        (fun _ h => bounded _ (List.mem_cons_of_mem _ h))

theorem one (hdr heap : Memory) (events : ∀ e ∈ es, EventSafe table e)
    (moves : ∀ a ∈ data, TransferSafe table a)
    (bounded : ∀ w ∈ xs, table ≤ w.2.1 ∧ w.2.1+8 ≤ table+96) :
    batch (overlay table hdr heap) es data xs =
      overlay table (HeaderWords.run hdr (xs.map Prod.snd)) (TransferPhysical.batch heap 0 es data) := by
  have proj := projections xs (schedule 0 es data)
  rw [batch, split hdr heap, proj.1, proj.2, scheduled]
  · rw [proj.1]
    exact safe 0 events moves
  · rw [proj.2]
    intro w mem
    obtain ⟨x, present, rfl⟩ := List.mem_map.mp mem
    exact bounded x present

-- Check each bucket source in the actual state at its transfer, not
-- just in a state with the same final contents.
def source (m : Memory) : Action → Prop
  | .event _ => True
  | .transfer a => TransferImage.localSource a = false → Holds m a.src a.input

def inputs (m : Memory) : List Step → Prop
  | [] => True
  | .action a :: tail => source m a ∧ inputs (perform m a) tail
  | .write w :: tail => inputs (HeaderWords.store m w.1 w.2) tail

private def observed (m : Memory) : List Action → Prop
  | [] => True
  | a :: tail => source m a ∧ observed (perform m a) tail

private theorem validInput (hdr heap : Memory) {a : Action} (ok : Safe table a) :
    source (overlay table hdr heap) a ↔ source heap a := by
  cases a with
  | event => rfl
  | transfer a =>
    rw [source, source, HeaderDisjoint.overlay_source hdr heap (a := a) ok]

private theorem framedReads (hdr heap : Memory) {steps : List Step}
    (allowed : ∀ a ∈ actions steps, Safe table a)
    (bounded : ∀ w ∈ writes steps, table ≤ w.1 ∧ w.1+8 ≤ table+96) :
    inputs (overlay table hdr heap) steps ↔ observed heap (actions steps) := by
  induction steps generalizing hdr heap with
  | nil => rfl
  | cons step steps ih =>
    cases step with
    | action a =>
      rw [actions] at allowed
      have ok := allowed a (List.mem_cons_self ..)
      rw [inputs, actions, observed, validInput hdr heap ok, framed hdr heap ok]
      exact and_congr_right fun _ => ih hdr (perform heap a)
        (fun _ h => allowed _ (List.mem_cons_of_mem _ h)) bounded
    | write w =>
      rw [writes] at bounded
      obtain ⟨lo, hi⟩ := bounded w (List.mem_cons_self ..)
      rw [inputs, HeaderDisjoint.overlay_store hdr heap lo hi]
      exact ih (HeaderWords.store hdr w.1 w.2) heap allowed
        (fun _ h => bounded _ (List.mem_cons_of_mem _ h))

private theorem eventReads (heap : Memory) (es : List Event) (tail : List Action) :
    observed heap (es.map Action.event ++ tail) ↔ observed (es.foldl release heap) tail := by
  induction es generalizing heap with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, List.cons_append, observed, source, true_and, perform, ih, List.foldl_cons]

private theorem observedReads (heap : Memory) (clock : Nat) (es : List Event) (data : List Sample) :
    observed heap (schedule clock es data) ↔ TransferPhysical.reads heap clock es data := by
  induction data generalizing heap clock es with
  | nil => simpa [schedule, observed, TransferPhysical.reads] using eventReads heap es []
  | cons a data ih =>
    rw [schedule, eventReads, observed, source, perform, ih, TransferPhysical.reads]

theorem reads (hdr heap : Memory) (events : ∀ e ∈ es, EventSafe table e)
    (moves : ∀ a ∈ data, TransferSafe table a)
    (bounded : ∀ w ∈ xs, table ≤ w.2.1 ∧ w.2.1+8 ≤ table+96) :
    inputs (overlay table hdr heap) (inject xs (schedule 0 es data)) ↔
      TransferPhysical.reads heap 0 es data := by
  have proj := projections xs (schedule 0 es data)
  rw [framedReads hdr heap, proj.1, observedReads]
  · rw [proj.1]
    exact safe 0 events moves
  · rw [proj.2]
    intro w mem
    obtain ⟨x, present, rfl⟩ := List.mem_map.mp mem
    exact bounded x present

private def ties : List Timed := [(0,1024,0), (1,1040,1), (1,1024,2048), (2,1032,1)]

private def fixture : List Action :=
  [.event (.grant ⟨1,2048,48⟩), .transfer ⟨1,1,512,2048,48,[0,0],[0,0]⟩]

theorem controls :
    decide (Ordered 2 ties) = true ∧ stamps 0 (inject ties fixture) = ties ∧
    decide (Ordered 1 ties) = false ∧
    decide (Ordered 2 [(2,1040,1), (1,1024,2048)]) = false ∧
    stamps 0 (inject [(2,1040,1), (1,1024,2048)] fixture) ≠ [(2,1040,1), (1,1024,2048)] := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``size
  checkNativeProofAxioms ``count
  checkNativeProofAxioms ``chronology
  checkNativeProofAxioms ``projections
  checkNativeProofAxioms ``safe
  checkNativeProofAxioms ``scheduled
  checkNativeProofAxioms ``split
  checkNativeProofAxioms ``one
  checkNativeProofAxioms ``reads
  checkNativeProofAxioms ``controls

end NativeProof.HeaderMerge
