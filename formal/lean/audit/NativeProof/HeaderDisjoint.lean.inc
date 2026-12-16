import HeaderWords
import TransferPhysical

/-!
A single inline table occupies the 96 bytes starting at the same
address throughout one run. Its fields can be interleaved with bucket
copies, assignments and releases. Framing an arbitrary table image
preserves both the reads and the results of the bucket interpreter.
-/
namespace NativeProof.HeaderDisjoint
open Arena (Event Block)
open ArenaTrace (Groups)
open TransferRange (Sample)
open TransferBytes (Memory Holds)
open TransferPhysical (release change batch reads run sources blank)

-- A zero-length move does not access even its first byte.
abbrev Gap (table p n : Nat) := n = 0 ∨ p+n ≤ table ∨ table+96 ≤ p

def block : Event → Block
  | .grant b | .free b => b

abbrev EventSafe (table : Nat) (e : Event) :=
  Gap table (block e).base (block e).size

abbrev TransferSafe (table : Nat) (a : Sample) :=
  a.width = a.input.length * 24 ∧ Gap table a.src a.width ∧ Gap table a.dst a.width

abbrev Separate (table : Nat) (calls : Groups) (stop : List Event) (traces : List (List Sample)) :=
  (∀ es ∈ calls, ∀ e ∈ es, EventSafe table e) ∧
  (∀ e ∈ stop, EventSafe table e) ∧
  ∀ xs ∈ traces, ∀ a ∈ xs, TransferSafe table a

def apart (table : Nat) (calls : Groups) (stop : List Event) (traces : List (List Sample)) :=
  decide (Separate table calls stop traces)

def overlay (table : Nat) (hdr heap : Memory) : Memory :=
  fun p => if table ≤ p ∧ p < table+96 then hdr p else heap p

variable {table p x : Nat} {e : Event} {a : Sample} {es stop : List Event}
  {xs : List Sample} {calls : Groups} {traces : List (List Sample)}

theorem separated (ok : apart table calls stop traces = true) :
    Separate table calls stop traces := of_decide_eq_true ok

theorem inside (hdr heap : Memory) (lo : table ≤ p) (hi : p < table+96) :
    overlay table hdr heap p = hdr p := if_pos ⟨lo,hi⟩

theorem outside (hdr heap : Memory) (away : p < table ∨ table+96 ≤ p) :
    overlay table hdr heap p = heap p := if_neg (by omega)

theorem overlay_store (hdr heap : Memory) (lo : table ≤ p) (hi : p+8 ≤ table+96) :
    HeaderWords.store (overlay table hdr heap) p x =
      overlay table (HeaderWords.store hdr p x) heap := by
  funext q
  by_cases inner : table ≤ q ∧ q < table+96
  · simp only [HeaderWords.store, TransferBytes.place, overlay, if_pos inner]
  · have miss : ¬(p ≤ q ∧ q < p + (TableABI.word 8 x).length) := by
      change ¬(p ≤ q ∧ q < p+8)
      omega
    simp only [HeaderWords.store, TransferBytes.place, overlay, if_neg inner, if_neg miss]

theorem overlay_release (hdr heap : Memory) (ok : EventSafe table e) :
    release (overlay table hdr heap) e = overlay table hdr (release heap e) := by
  cases e with
  | grant => rfl
  | free b =>
    change Gap table b.base b.size at ok
    unfold Gap at ok
    funext p
    by_cases inner : table ≤ p ∧ p < table+96
    · have miss : ¬(b.base ≤ p ∧ p < b.base+b.size) := by omega
      simp only [release, TransferExpand.clear, overlay, if_pos inner, if_neg miss]
    · simp only [release, TransferExpand.clear, overlay, if_neg inner]

theorem overlay_change (hdr heap : Memory) (ok : TransferSafe table a) :
    change (overlay table hdr heap) a = overlay table hdr (change heap a) := by
  obtain ⟨width,src,dst⟩ := ok
  unfold Gap at src dst
  unfold change
  split
  · rfl
  split
  · funext p
    by_cases inner : table ≤ p ∧ p < table+96
    · have miss : ¬(a.dst ≤ p ∧ p < a.dst+(TransferBytes.bytes a.input).length) := by
        rw [TransferBytes.size]
        omega
      simp only [TransferBytes.write, TransferBytes.place, overlay, if_pos inner, if_neg miss]
    · simp only [TransferBytes.write, TransferBytes.place, overlay, if_neg inner]
  · funext p
    by_cases moved : a.dst ≤ p ∧ p < a.dst+a.width
    · have away : ¬(table ≤ p ∧ p < table+96) := by omega
      have fromSrc : ¬(table ≤ a.src+(p-a.dst) ∧ a.src+(p-a.dst) < table+96) := by omega
      simp only [TransferBytes.move, overlay, if_pos moved, if_neg away, if_neg fromSrc]
    · simp only [TransferBytes.move, overlay, if_neg moved]

theorem overlay_source (hdr heap : Memory) (ok : TransferSafe table a) :
    Holds (overlay table hdr heap) a.src a.input ↔ Holds heap a.src a.input := by
  obtain ⟨width,src,_⟩ := ok
  unfold Gap at src
  have same (i : Nat) (bound : i < (TransferBytes.bytes a.input).length) :
      overlay table hdr heap (a.src+i) = heap (a.src+i) := by
    rw [TransferBytes.size] at bound
    exact outside hdr heap (by omega)
  exact ⟨fun read i h => (same i h).symm.trans (read i h),
         fun read i h => (same i h).trans (read i h)⟩

theorem overlay_events (hdr heap : Memory) (safe : ∀ e ∈ es, EventSafe table e) :
    es.foldl release (overlay table hdr heap) = overlay table hdr (es.foldl release heap) := by
  induction es generalizing heap with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons, List.foldl_cons, overlay_release hdr heap (safe e (by simp))]
    exact ih _ (fun x hx => safe x (List.mem_cons_of_mem _ hx))

-- The fold must use just the events up to the next sample's tick.
-- This also covers a free between two samples in the same call.
theorem overlay_batch (hdr heap : Memory) (clock : Nat)
    (events : ∀ e ∈ es, EventSafe table e) (moves : ∀ a ∈ xs, TransferSafe table a) :
    (reads (overlay table hdr heap) clock es xs ↔ reads heap clock es xs) ∧
    batch (overlay table hdr heap) clock es xs = overlay table hdr (batch heap clock es xs) := by
  induction xs generalizing heap clock es with
  | nil => exact ⟨Iff.rfl, overlay_events hdr heap events⟩
  | cons a xs ih =>
    have safe := moves a (List.mem_cons_self ..)
    have before := overlay_events (es := es.take (a.tick-clock)) hdr heap
      (fun e h => events e (List.mem_of_mem_take h))
    have later := ih (es := es.drop (a.tick-clock))
      (change ((es.take (a.tick-clock)).foldl release heap) a) a.tick
      (fun e h => events e (List.mem_of_mem_drop h))
      (fun b h => moves b (List.mem_cons_of_mem _ h))
    simp [reads, batch, before, overlay_change hdr _ safe, overlay_source hdr _ safe,
      later.1, later.2]

variable {heap last : Memory} {images : List Memory}

theorem overlay_run (hdr : Memory) (ok : Separate table calls stop traces)
    (ran : run heap calls traces = some (last, images)) :
    (sources (overlay table hdr heap) calls traces ↔ sources heap calls traces) ∧
    run (overlay table hdr heap) calls traces =
      some (overlay table hdr last, images.map (overlay table hdr)) := by
  induction calls generalizing heap traces images with
  | nil =>
    cases traces with
    | nil =>
      cases Option.some.inj ran
      exact ⟨Iff.rfl, rfl⟩
    | cons => contradiction
  | cons es calls ih =>
    cases traces with
    | nil => contradiction
    | cons xs traces =>
      have here := overlay_batch hdr heap 0 (ok.1 es (List.mem_cons_self ..))
        (ok.2.2 xs (List.mem_cons_self ..))
      have rest : Separate table calls stop traces :=
        ⟨fun row h => ok.1 row (List.mem_cons_of_mem _ h), ok.2.1,
          fun row h => ok.2.2 row (List.mem_cons_of_mem _ h)⟩
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at ran
      obtain ⟨⟨final, history⟩, tail, eq⟩ := ran
      cases eq
      obtain ⟨before, after⟩ := ih rest tail
      simp [sources, run, here.1, here.2, before, after]

-- No byte of a previously reconstructed object can be hidden by
-- overlaying the table. The bucket run starts with no initialized bytes.
theorem preserves (hdr : Memory) (ok : Separate table calls stop traces)
    (ran : run blank calls traces = some (last, images))
    (m : Memory) (seen : m ∈ images) (ptr : Nat) (data : List Nat) (known : Holds m ptr data) :
    Holds (overlay table hdr m) ptr data := by
  have same := (overlay_run blank ok ran).2
  have init : overlay table blank blank = blank := by
    funext p
    simp [overlay]
  rw [init, ran] at same
  have located : m ∈ images.map (overlay table blank) := by
    rw [← (Prod.mk.inj (Option.some.inj same)).2]
    exact seen
  obtain ⟨image, _, eq⟩ := List.mem_map.mp located
  intro i bound
  have get := known i bound
  by_cases inner : table ≤ ptr+i ∧ ptr+i < table+96
  · rw [← eq, inside blank image inner.1 inner.2, List.getElem?_eq_getElem bound] at get
    contradiction
  · rw [outside hdr m (by omega)]
    exact get

def Verified (table : Nat) (calls : Groups) (stop : List Event) (traces : List (List Sample)) : Prop :=
  Separate table calls stop traces ∧
  ∃ final history, run blank calls traces = some (final, history) ∧
    ∀ hdr, sources (overlay table hdr blank) calls traces ∧
      run (overlay table hdr blank) calls traces =
        some (overlay table hdr final, history.map (overlay table hdr)) ∧
      stop.foldl release (overlay table hdr final) = overlay table hdr blank ∧
      ∀ m ∈ history, ∀ ptr data, Holds m ptr data → Holds (overlay table hdr m) ptr data

theorem verify {fields : List (List ArenaFields.Sample)}
    (ok : apart table calls stop traces = true)
    (physical : TransferPhysical.Verified calls stop traces fields) :
    Verified table calls stop traces := by
  have sep := separated ok
  obtain ⟨valid, final, history, ran, cleanup, _⟩ := physical
  refine ⟨sep, final, history, ran, ?_⟩
  intro hdr
  obtain ⟨readsAll, replay⟩ := overlay_run hdr sep ran
  exact ⟨readsAll.mpr valid, replay, by rw [overlay_events hdr final sep.2.1, cleanup],
    preserves hdr sep ran⟩

private def probe : Sample := ⟨0,0,1000,1120,24,[0],[0]⟩

theorem controls :
    apart 1024 [[.grant ⟨1,1120,48⟩]] [.free ⟨1,1120,48⟩] [[probe]] = true ∧
    apart 1024 [[.grant ⟨1,1112,48⟩]] [] [] = false ∧
    apart 1024 [] [.free ⟨1,1016,16⟩] [] = false ∧
    apart 1024 [] [] [[{probe with src := 1001}]] = false ∧
    apart 1024 [] [] [[{probe with dst := 1119}]] = false ∧
    apart 1024 [] [] [[{probe with width := 0}]] = false ∧
    apart 1024 [] [] [[⟨4,0,1072,1024,0,[],[]⟩]] = true := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``separated
  checkNativeProofAxioms ``inside
  checkNativeProofAxioms ``outside
  checkNativeProofAxioms ``overlay_store
  checkNativeProofAxioms ``overlay_release
  checkNativeProofAxioms ``overlay_change
  checkNativeProofAxioms ``overlay_source
  checkNativeProofAxioms ``overlay_events
  checkNativeProofAxioms ``overlay_batch
  checkNativeProofAxioms ``overlay_run
  checkNativeProofAxioms ``preserves
  checkNativeProofAxioms ``verify
  checkNativeProofAxioms ``controls

end NativeProof.HeaderDisjoint
