import ProvenanceReads
import ArenaPlan

/-!
Reconstruct the search before the edit. The incoming key is in a
caller cell. A stored key is at offset 48 times its index within the
selected bucket. Retain even probes that compare lengths and load no
bytes, and stop at the first match.
-/
namespace NativeProof.PlainPlan
open GetAllocation (Bytes)
open TableReplay (Input Report inputs reports)
open PayloadFixture (arguments Arguments)
open PayloadReplay (Call recorded)
open PayloadLedger (Buffers buffers)
open ObservedHistory (index)

inductive Use where
  | probe (entry owner : Nat)
  | read (entry : Option Nat) (owner offset : Nat) (byte : Int)
  deriving DecidableEq, Repr

structure Row where
  slot : Nat
  query : Nat
  buffer : Nat
  len : Nat
  cap : Nat
  purchases : List (Nat × Nat)
  uses : List Use
  deriving DecidableEq, Repr

def compare (entry stored query : Nat) : Nat → Bytes → Bytes → List Use
  | j, a :: xs, b :: ys =>
    .read (some entry) stored j a :: .read none query j b ::
      if a = b then compare entry stored query (j+1) xs ys else []
  | _, _, _ => []

abbrev Entries := List ((Bytes × Bytes) × (Nat × Nat))

def search (query : Nat) (key : Bytes) (entry : Nat) : Entries → List Use
  | [] => []
  | ((k, _), (p, _)) :: rest =>
    let loads := if k.length = key.length then compare entry p query 0 k key else []
    .probe entry p :: (loads ++ if k = key then [] else search query key (entry+1) rest)

def reads (row : Nat) : Use → Option ProvenanceReads.Sample
  | .probe _ _ => none
  | .read _ owner offset byte => some ((row, owner, offset), byte)

theorem compare_reads (row entry stored query j : Nat) (k v : Bytes) :
    (compare entry stored query j k v).filterMap (reads row) =
      ProvenanceReads.compareKeys row stored query j k v := by
  induction k generalizing j v with
  | nil => cases v <;> rfl
  | cons a xs ih =>
    cases v with
    | nil => rfl
    | cons b ys =>
      by_cases h : a = b <;>
        simp [compare, ProvenanceReads.compareKeys, reads, h, ih]

theorem search_reads (row query : Nat) (key : Bytes) (entry : Nat) (es : Entries) :
    (search query key entry es).filterMap (reads row) =
      ProvenanceReads.search row query key es := by
  induction es generalizing entry with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨⟨k, v⟩, p, q⟩ := e
    simp only [search, List.filterMap_cons, reads, ProvenanceReads.search, List.filterMap_append]
    split <;> split <;> simp only [List.filterMap_nil, compare_reads, ih]

def trace (t : HistoryTable.TableState) (ids : Fin 4 → List (Nat × Nat)) (storage : Fin 4 → Nat) :
    List Input → List Arguments → List Report → List Call → List Buffers → Option (List Row)
  | [], [], [], [], [] => some []
  | x :: xs, a :: args, r :: rs, c :: cs, b :: bs => do
    let i := SearchRead.bucket x.key
    let chain := t.buckets i
    guard (chain.length = (ids i).length)
    let hashReads := x.key.zipIdx.map (fun p => Use.read none a.1.1 p.2 p.1)
    let probes := search a.1.1 x.key 0 (chain.zip (ids i))
    let rest ← trace (TableReplay.decode r) (index c.buckets) (index b.storage) xs args rs cs bs
    return ⟨i.val, a.1.1, storage i, chain.length, t.capacity i, ArenaPlan.payloads a,
      hashReads ++ probes⟩ :: rest
  | _, _, _, _, _ => none

def loads (n : Nat) : List Row → List ProvenanceReads.Sample
  | [] => []
  | r :: rs => r.uses.filterMap (reads n) ++ loads (n+1) rs

theorem project (n : Nat) (t : HistoryTable.TableState)
    (ids : Fin 4 → List (Nat × Nat)) (storage : Fin 4 → Nat)
    (xs : List Input) (args : List Arguments) (rs : List Report) (cs : List Call)
    (bs : List Buffers) (rows : List Row) (done : trace t ids storage xs args rs cs bs = some rows) :
    ProvenanceReads.trace n t ids xs args rs cs = some (loads n rows) := by
  induction xs generalizing n t ids storage args rs cs bs rows with
  | nil =>
    cases args <;> cases rs <;> cases cs <;> cases bs <;> simp [trace] at done
    subst rows
    rfl
  | cons x xs ih =>
    cases args with
    | nil => simp [trace] at done
    | cons a args =>
      cases rs with
      | nil => simp [trace] at done
      | cons r rs =>
        cases cs with
        | nil => simp [trace] at done
        | cons c cs =>
          cases bs with
          | nil => simp [trace] at done
          | cons b bs =>
            simp only [trace, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
              Option.some.injEq] at done
            obtain ⟨_, ok, rest, ran, rfl⟩ := done
            have hash : (x.key.zipIdx.map (fun p => Use.read none a.1.1 p.2 p.1)).filterMap (reads n) =
                x.key.zipIdx.map (fun p => ((n, a.1.1, p.2), p.1)) := by
              induction x.key.zipIdx <;> simp [reads, *]
            simp only [ProvenanceReads.trace, ok, Option.bind_eq_bind, Option.bind_some,
              ih (n+1) _ _ _ _ _ _ _ _ ran, loads, List.filterMap_append, hash,
              search_reads, List.append_assoc]
            rfl

def plan := trace HistoryTable.initial (fun _ => []) (fun _ => 0) inputs arguments reports
  recorded.calls buffers

def rows := plan.getD []

theorem computed : plan = some rows ∧ rows.length = 35 ∧
    (rows.map Row.uses).flatten.length = 192 ∧
    ((rows.map Row.uses).flatten.filter (fun u => (reads 0 u).isNone)).length = 56 := by
  decide +kernel

theorem agreed : loads 1 rows = ProvenanceReads.samples := by
  have eq := project 1 _ _ _ _ _ _ _ _ _ computed.1
  exact Option.some.inj (eq.symm.trans ProvenanceReads.ordered.1)

theorem replay :
    ∃ last steps, PayloadHistory.run PayloadFixture.supply 0
      (PayloadCleanup.start PayloadObserved.empty PayloadFixture.bank) inputs =
        some (last, steps, PayloadHistory.replies reports) ∧
      (TableReplay.replay HistoryTable.initial inputs).bind (fun rs =>
        trace HistoryTable.initial (fun _ => []) (fun _ => 0) inputs arguments rs
          (PayloadReplay.observe steps).calls buffers) = some rows := by
  obtain ⟨last, steps, ran, seen, _⟩ := PayloadObserved.full
  refine ⟨last, steps, ran, ?_⟩
  rw [seen, TableReplay.confirmed, Option.bind_some]
  exact computed.1

run_cmd do
  checkNativeProofAxioms ``compare_reads
  checkNativeProofAxioms ``search_reads
  checkNativeProofAxioms ``project
  checkNativeProofAxioms ``computed
  checkNativeProofAxioms ``agreed
  checkNativeProofAxioms ``replay

end NativeProof.PlainPlan
