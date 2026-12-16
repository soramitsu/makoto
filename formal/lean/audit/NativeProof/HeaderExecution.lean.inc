import HeaderPrefix
import HeaderBinding

/-!
Execute the stores, transfers and allocator events in one address space.
Only the timed words enter the interpreter. Neither the observed table
images nor the bucket snapshots initialize memory at a call boundary.
-/
namespace NativeProof.HeaderExecution
open TransferBytes (Memory Holds)
open TransferPhysical (blank release)
open HeaderTrace (Capture walk)
open HeaderWords (Value Represents)
open HeaderMerge (Timed batch)
open HeaderDisjoint (Separate overlay)
open TransferRange (Sample)
open ArenaTrace (Groups)
open Arena (Event)

def start (table : Nat) : Memory := overlay table (HeaderWords.initialize blank table) blank

def run (m : Memory) :
    Groups → List (List Sample) → List (List Timed) → Option (Memory × List Memory)
  | [], [], [] => some (m, [])
  | es :: calls, data :: ts, xs :: rest => do
    let after := batch m es data xs
    let (last, images) ← run after calls ts rest
    return (last, after :: images)
  | _, _, _ => none

def Rows (table : Nat) (m : Memory) : Groups → List (List Sample) → List Capture → Prop
  | [], [], [] => True
  | es :: calls, data :: ts, c :: cs =>
    HeaderPrefix.Row table m es data c ∧ Rows table (batch m es data c.items) calls ts cs
  | _, _, _ => False

-- Each post-state represents the complete table and shares its other
-- bytes with the corresponding execution on bucket descriptors alone.
structure Paired (table : Nat) (cs : List Capture) (heaps states : List Memory) : Prop where
  lengths : states.length = cs.length ∧ states.length = heaps.length
  tables : ∀ (i : Nat) (vs : List Value), (cs.map Capture.after)[i]? = some vs →
    ∃ m, states[i]? = some m ∧ Represents m table vs
  buckets : ∀ (i : Nat) (b : Memory), heaps[i]? = some b →
    ∃ hdr, states[i]? = some (overlay table hdr b)

variable {table : Nat} {cs : List Capture} {c : Capture} {calls : Groups}
  {fs : List PlainTrace.Frame} {ts : List (List Sample)} {stop : List Event}
  {hdr heap last : Memory} {heaps states : List Memory} {vs : List Value}
  {edits : List HeaderPlan.Edit} {ks : List Nat}

theorem extend (paired : Paired table cs heaps states)
    (after : Represents hdr table c.after) (b : Memory) :
    Paired table (c :: cs) (b :: heaps) (overlay table hdr b :: states) := by
  refine ⟨⟨congrArg Nat.succ paired.lengths.1, congrArg Nat.succ paired.lengths.2⟩,
    ?_, ?_⟩
  · intro i vals atRow
    cases i with
    | zero =>
      cases Option.some.inj atRow
      exact ⟨_, rfl, HeaderPrefix.carries b after⟩
    | succ i => exact paired.tables i vals atRow
  · intro i m atRow
    cases i with
    | zero =>
      cases Option.some.inj atRow
      exact ⟨hdr, rfl⟩
    | succ i => exact paired.buckets i m atRow

theorem simulate (ok : walk table vs edits ks calls fs ts cs = true)
    (before : Represents hdr table vs) (sep : Separate table calls stop ts)
    (reads : TransferPhysical.sources heap calls ts)
    (ran : TransferPhysical.run heap calls ts = some (last, heaps)) :
    Rows table (overlay table hdr heap) calls ts cs ∧
    ∃ final states, run (overlay table hdr heap) calls ts (cs.map Capture.items) =
      some (overlay table final last, states) ∧ Paired table cs heaps states := by
  induction calls generalizing heap hdr vs edits ks fs ts cs heaps with
  | nil =>
    cases edits with
    | cons => cases ks <;> contradiction
    | nil =>
      cases ks <;> cases fs <;> cases ts <;> cases cs <;> try contradiction
      cases Option.some.inj ran
      exact ⟨trivial, hdr, [], rfl, ⟨by simp, by simp, by simp⟩⟩
  | cons es calls ih =>
    cases edits with
    | nil => cases ks <;> contradiction
    | cons e edits =>
      cases ks with
      | nil => contradiction
      | cons k ks =>
        cases fs with
        | nil => contradiction
        | cons f fs =>
          cases ts with
          | nil => contradiction
          | cons data ts =>
            cases cs with
            | nil => contradiction
            | cons c cs =>
              simp only [walk, Bool.and_eq_true, HeaderTrace.test, decide_eq_true_eq] at ok
              obtain ⟨⟨rfl, row⟩, rest⟩ := ok
              rw [TransferPhysical.sources] at reads
              have ev := sep.1 es (List.mem_cons_self ..)
              have tr := sep.2.2 data (List.mem_cons_self ..)
              have later : Separate table calls stop ts :=
                ⟨fun _ h => sep.1 _ (List.mem_cons_of_mem _ h), sep.2.1,
                 fun _ h => sep.2.2 _ (List.mem_cons_of_mem _ h)⟩
              obtain ⟨valid, step, after⟩ := HeaderPrefix.one row before ev tr reads.1
              simp only [TransferPhysical.run, Option.bind_eq_bind, Option.bind_eq_some_iff,
                Option.pure_def, Option.some.injEq] at ran
              obtain ⟨⟨final, history⟩, tail, eq⟩ := ran
              cases eq
              obtain ⟨rows, finish, states, execution, paired⟩ := ih rest after later reads.2 tail
              refine ⟨⟨valid, ?_⟩, finish, _, ?_, extend paired after _⟩
              · rw [step]
                exact rows
              · simp only [List.map_cons, run, step, execution]
                rfl

def Boundaries (table : Nat) (calls : Groups) (states : List Memory) : Prop :=
  ∀ (i : Nat) (t : HeaderPlan.Image), HeaderPlan.history[i]? = some t →
    ∃ s m, Arena.run Arena.empty (calls.take (i+1)).flatten = some s ∧
      Arena.Good s ∧ states[i]? = some m ∧
      ∀ slot : Fin 4, ∃ v, HeaderWords.read m (table + slot.val*24) = some v ∧
        HeaderBinding.Bound s (HeaderBinding.owners calls i) (ObservedHistory.index t slot) v

theorem bound (paired : Paired table cs heaps states)
    (live : HeaderBinding.Verified calls (cs.map Capture.after)) : Boundaries table calls states := by
  intro i t atRow
  obtain ⟨s, values, ran, good, pos, snapshot, rep, _⟩ := live.each i t atRow
  obtain ⟨m, seen, tableState⟩ := paired.tables i values pos
  exact ⟨s, m, ran, good, seen, HeaderBinding.readback good rep snapshot tableState⟩

structure Verified (table : Nat) (calls : Groups) (stop : List Event) (fs : List PlainTrace.Frame)
    (ts : List (List Sample)) (cs : List Capture) (fields : List (List ArenaFields.Sample)) : Prop where
  stores : HeaderTrace.Verified table calls fs ts cs
  rows : Rows table (start table) calls ts cs
  execution : ∃ final states hdr,
    run (start table) calls ts (cs.map Capture.items) = some (final, states) ∧
    stop.foldl release final = overlay table hdr blank ∧
    states.length = 35 ∧ states.length = fields.length ∧ Boundaries table calls states ∧
    ∀ (i : Nat) (row : List ArenaFields.Sample), fields[i]? = some row →
      ∃ m, states[i]? = some m ∧ ∀ d ∈ row, Holds m d.1 [d.2]

theorem verify {fields : List (List ArenaFields.Sample)}
    (ok : HeaderTrace.check table calls fs ts cs = true)
    (apart : HeaderDisjoint.apart table calls stop ts = true)
    (physical : TransferPhysical.Verified calls stop ts fields)
    (live : HeaderBinding.Verified calls (cs.map Capture.after)) :
    Verified table calls stop fs ts cs fields := by
  have sep := HeaderDisjoint.separated apart
  obtain ⟨reads, last, heaps, ran, empty, length, observed⟩ := physical
  obtain ⟨rows, hdr, states, execution, paired⟩ :=
    simulate ok (HeaderWords.initialized blank table).1 sep reads ran
  refine ⟨HeaderTrace.verify ok, rows, _, states, hdr, execution, ?_, ?_,
    paired.lengths.2.trans length, bound paired live, ?_⟩
  · rw [HeaderDisjoint.overlay_events hdr last sep.2.1, empty]
  · exact paired.lengths.1.trans (by simpa using live.lengths.2)
  · intro i row pos
    obtain ⟨m, seen, cells⟩ := observed i row pos
    obtain ⟨h, atRow⟩ := paired.buckets i m seen
    refine ⟨_, atRow, ?_⟩
    intro d mem
    exact HeaderDisjoint.preserves h sep ran m (List.mem_of_getElem? seen) _ _ (cells d mem)

run_cmd do
  checkNativeProofAxioms ``extend
  checkNativeProofAxioms ``simulate
  checkNativeProofAxioms ``bound
  checkNativeProofAxioms ``verify

end NativeProof.HeaderExecution
