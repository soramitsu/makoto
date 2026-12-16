import TransferSequence
import TransferExpand

/-!
The byte interpreter uses no post-call snapshot, destination bytes or
payload identity labels as input. For moves between buckets it reads
only its own pre-state. Local arguments supply the bytes to append or
replace. A local save observes the corresponding bytes of the bucket.
-/
namespace NativeProof.TransferPhysical
open Arena (Block State Event Good)
open ArenaTrace (Groups)
open TransferPlan (Op plan)
open TransferRange (Sample)
open TransferImage (Heap expire effect localSource localResult)
open TransferFits (Fits)
open TransferExpand (expand clear Whole)
open TransferSequence (Batch Series)
open TransferBytes (Memory Holds write move)

def release (m : Memory) : Event → Memory
  | .grant _ => m
  | .free b => clear m b

def change (m : Memory) (a : Sample) : Memory :=
  if localResult a then m
  else if localSource a then write m a.dst a.input
  else move m a.dst a.src a.width

def batch (m : Memory) (clock : Nat) (es : List Event) : List Sample → Memory
  | [] => es.foldl release m
  | a :: tail =>
    let old := (es.take (a.tick-clock)).foldl release m
    batch (change old a) a.tick (es.drop (a.tick-clock)) tail

def reads (m : Memory) (clock : Nat) (es : List Event) : List Sample → Prop
  | [] => True
  | a :: tail =>
    let old := (es.take (a.tick-clock)).foldl release m
    (localSource a = false → Holds old a.src a.input) ∧
    reads (change old a) a.tick (es.drop (a.tick-clock)) tail

def run (m : Memory) : Groups → List (List Sample) → Option (Memory × List Memory)
  | [], [] => some (m, [])
  | es :: calls, data :: traces => do
    let next := batch m 0 es data
    let (last, history) ← run next calls traces
    return (last, next :: history)
  | _, _ => none

def sources (m : Memory) : Groups → List (List Sample) → Prop
  | [], [] => True
  | es :: calls, data :: traces =>
    reads m 0 es data ∧ sources (batch m 0 es data) calls traces
  | _, _ => False

variable {s t : State} {h next last : Heap} {es stop : List Event} {b : Block}
  {clock : Nat} {data : List Sample} {ops : List Op} {a : Sample}
  {calls : Groups} {schedule : List (List Op)} {traces : List (List Sample)}
  {history : List Heap}

theorem whole (ok : Good s) (fits : Fits s h) (live : b ∈ s.live) : Whole h b := by
  intro d mem
  obtain ⟨c, occupied, i, start, bound⟩ := fits d mem
  by_cases same : c = b
  · subst c
    omega
  · have gap := (ok.separate c occupied b live same).2
    unfold Arena.Apart at gap
    omega

theorem events (ok : Good s) (fits : Fits s h) (done : Arena.run s es = some t) :
    es.foldl release (expand h) = expand (es.foldl expire h) := by
  induction es generalizing h s with
  | nil => rfl
  | cons e es ih =>
    rw [Arena.run, Option.bind_eq_some_iff] at done
    obtain ⟨mid, step, tail⟩ := done
    have state := Arena.preserve ok step
    have present : Fits mid (expire h e) :=
      TransferFits.events (es := [e]) ok fits (by simp [Arena.run, step])
    have unroll : release (expand h) e = expand (expire h e) := by
      cases e with
      | grant => rfl
      | free b =>
        simp only [Arena.step] at step
        split at step
        · rename_i live
          exact (TransferExpand.expand_free (whole ok fits live)).symm
        · contradiction
    rw [List.foldl_cons, List.foldl_cons, unroll]
    exact ih state present tail

theorem operation (ok : Good s) (fits : Fits s h) (done : effect h a = some next) :
    (localSource a = false → Holds (expand h) a.src a.input) ∧
    change (expand h) a = expand next := by
  unfold effect at done
  split at done
  · rename_i valid
    obtain ⟨same, width, origin⟩ := valid
    cases Option.some.inj done
    have read (fromHeap : localSource a = false) : Holds (expand h) a.src a.input :=
      TransferExpand.expand_fetch (TransferFits.aligned ok fits)
        (origin.resolve_left (by simp [fromHeap]))
    refine ⟨read, ?_⟩
    unfold change
    split
    · rfl
    · rw [TransferExpand.expand_install, same]
      cases tag : localSource a with
      | true => rfl
      | false =>
        exact (TransferBytes.transfer (dst := a.dst) (read tag) width rfl).asWrite
  · contradiction

theorem simulate (ok : Good s) (fits : Fits s h) (done : Batch s h clock es ops data t last) :
    reads (expand h) clock es data ∧ batch (expand h) clock es data = expand last := by
  induction ops generalizing h s clock es data with
  | nil =>
    cases data with
    | nil =>
      obtain ⟨ran, rfl, _⟩ := done
      exact ⟨trivial, events ok fits ran⟩
    | cons => contradiction
  | cons op ops ih =>
    cases data with
    | nil => contradiction
    | cons a data =>
      obtain ⟨mid, next, _, ran, good, before, _, applied, after, rest⟩ := done
      obtain ⟨read, updated⟩ := operation good before applied
      have eq := events ok fits ran
      rw [reads, batch]
      simp only [eq, updated]
      exact ⟨⟨read, (ih good after rest).1⟩, (ih good after rest).2⟩

theorem historyBytes (ok : Good s) (fits : Fits s h)
    (ordered : Series s h calls schedule traces history)
    (recorded : TransferImage.run h calls traces = some (last, history)) :
    sources (expand h) calls traces ∧
    run (expand h) calls traces = some (expand last, history.map expand) := by
  induction calls generalizing s h schedule traces history with
  | nil =>
    cases traces <;> simp_all [TransferImage.run, run, sources]
  | cons es calls ih =>
    cases schedule with
    | nil => contradiction
    | cons ops schedule =>
      cases traces with
      | nil => contradiction
      | cons data traces =>
        cases history with
        | nil => contradiction
        | cons next history =>
          obtain ⟨t, _, good, after, one, rest⟩ := ordered
          obtain ⟨read, updated⟩ := simulate ok fits one
          simp only [TransferImage.run, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.pure_def, Option.some.injEq] at recorded
          obtain ⟨mid, _, ⟨final, tail⟩, more, eq⟩ := recorded
          cases eq
          obtain ⟨left, right⟩ := ih good after rest more
          simp [sources, run, read, updated, left, right]

private theorem finish (ok : Good s) (fits : Fits s h)
    (ordered : Series s h calls schedule traces history)
    (recorded : TransferImage.run h calls traces = some (last, history))
    (done : Arena.run s calls.flatten = some t) : Fits t last := by
  induction calls generalizing s h schedule traces history with
  | nil =>
    cases traces with
    | nil =>
      cases Option.some.inj done
      cases Option.some.inj recorded
      exact fits
    | cons => contradiction
  | cons es calls ih =>
    cases schedule with
    | nil => contradiction
    | cons ops schedule =>
      cases traces with
      | nil => contradiction
      | cons data traces =>
        cases history with
        | nil => contradiction
        | cons next history =>
          obtain ⟨state, first, good, after, _, rest⟩ := ordered
          rw [List.flatten_cons, Arena.append, first, Option.bind_some] at done
          simp only [TransferImage.run, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.pure_def, Option.some.injEq] at recorded
          obtain ⟨mid, _, ⟨final, tail⟩, more, eq⟩ := recorded
          cases eq
          exact ih good after rest more done

private theorem alignedAt {i : Nat} {image : Heap}
    (ok : Good s) (fits : Fits s h) (ordered : Series s h calls schedule traces history)
    (seen : history[i]? = some image) : TransferExpand.Aligned image := by
  induction calls generalizing s h i schedule traces history with
  | nil => cases history <;> cases traces <;> cases schedule <;> simp_all [Series]
  | cons es calls ih =>
    cases schedule with
    | nil => contradiction
    | cons ops schedule =>
      cases traces with
      | nil => contradiction
      | cons data traces =>
        cases history with
        | nil => contradiction
        | cons next history =>
          obtain ⟨state, _, good, after, _, rest⟩ := ordered
          cases i with
          | zero =>
            cases Option.some.inj seen
            exact TransferFits.aligned good after
          | succ i => exact ih good after rest seen

def blank : Memory := fun _ => none

def Verified (calls : Groups) (stop : List Event) (traces : List (List Sample))
    (fields : List (List ArenaFields.Sample)) : Prop :=
  sources blank calls traces ∧
  ∃ final images, run blank calls traces = some (final, images) ∧
    stop.foldl release final = blank ∧ images.length = fields.length ∧
    ∀ (i : Nat) (row : List ArenaFields.Sample), fields[i]? = some row →
      ∃ m, images[i]? = some m ∧ ∀ d ∈ row, Holds m d.1 [d.2]

theorem verify {fields : List (List ArenaFields.Sample)}
    (full : ArenaTrace.full calls stop) (ranges : TransferTrace.check calls traces = true)
    (images : TransferImage.Verified calls stop traces fields) : Verified calls stop traces fields := by
  obtain ⟨last, history, ran, length, empty, snapshots⟩ := images
  have start : Fits Arena.empty [] := by simp [Fits]
  have ordered := TransferSequence.series Arena.initial start ranges TransferSequence.grid ran
  obtain ⟨read, execution⟩ := historyBytes Arena.initial start ordered ran
  refine ⟨read, expand last, history.map expand, execution, ?_, by simp [length], ?_⟩
  · obtain ⟨mid, initial, good, cleanup⟩ := Arena.cut Arena.initial full.2.2
    have lastFits := finish Arena.initial start ordered ran initial
    rw [events good lastFits cleanup, empty]
    rfl
  · intro i row atRow
    obtain ⟨image, existsAt, cells⟩ := snapshots i row atRow
    have ok := alignedAt Arena.initial start ordered existsAt
    refine ⟨expand image, ?_, ?_⟩
    · rw [List.getElem?_map, existsAt, Option.map_some]
    · intro d member
      exact TransferExpand.expand_lookup ok (cells d member)

run_cmd do
  checkNativeProofAxioms ``whole
  checkNativeProofAxioms ``events
  checkNativeProofAxioms ``operation
  checkNativeProofAxioms ``simulate
  checkNativeProofAxioms ``historyBytes
  checkNativeProofAxioms ``verify

end NativeProof.TransferPhysical
