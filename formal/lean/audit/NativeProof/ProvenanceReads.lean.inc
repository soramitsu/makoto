import PayloadObserved

/-!
Rebuild the ordered key reads of the direct table from the incoming
arguments, pre-call contents and pre-call owner serials. The observer
checks the call number, owner and offset at every byte load. Retain
the expected byte here to check each load against the allocation bank.
-/
namespace NativeProof.ProvenanceReads
open GetAllocation (Bytes)
open TableReplay (Input Report inputs reports)
open PayloadFixture (Arguments arguments bank)
open PayloadReplay (Call recorded)

abbrev Read := Nat × Nat × Nat
abbrev Sample := Read × Int

def reads : List Read := @reads@

-- A mismatch still reads both operands at the differing offset.
def compareKeys (row stored query : Nat) : Nat → Bytes → Bytes → List Sample
  | j, a :: xs, b :: ys =>
    ((row, stored, j), a) :: ((row, query, j), b) ::
      if a = b then compareKeys row stored query (j+1) xs ys else []
  | _, _, _ => []

def search (row query : Nat) (key : Bytes) :
    List ((Bytes × Bytes) × (Nat × Nat)) → List Sample
  | [] => []
  | ((k, _), (p, _)) :: rest =>
    let thisKey := if k.length = key.length then compareKeys row p query 0 k key else []
    thisKey ++ if k = key then [] else search row query key rest

def trace (row : Nat) (t : HistoryTable.TableState) (ids : Fin 4 → List (Nat × Nat)) :
    List Input → List Arguments → List Report → List Call → Option (List Sample)
  | [], [], [], [] => some []
  | x :: xs, a :: args, r :: rs, c :: cs => do
    let i := SearchRead.bucket x.key
    guard ((t.buckets i).length = (ids i).length)
    let hashReads := x.key.zipIdx.map (fun p => ((row, a.1.1, p.2), p.1))
    let probes := search row a.1.1 x.key ((t.buckets i).zip (ids i))
    let rest ← trace (row+1) (TableReplay.decode r) (ObservedHistory.index c.buckets) xs args rs cs
    return hashReads ++ probes ++ rest
  | _, _, _, _ => none

def plan := trace 1 HistoryTable.initial (fun _ => []) inputs arguments reports recorded.calls

def samples := plan.getD []

theorem ordered : plan = some samples ∧ samples.map Prod.fst = reads ∧ reads.length = 136 := by
  decide +kernel

-- The live keys are either in the inventory immediately before the call
-- or supplied as that call's input. The pre-call inventory is the exact
-- prefix destructor list checked in PayloadObserved.every.
abbrev Active (r : Read) :=
  0 < r.1 ∧ r.1 ≤ inputs.length ∧ 0 < r.2.1 ∧
    ((arguments[r.1-1]?).map (fun a => a.1.1) = some r.2.1 ∨
     r.2.1 ∈ recorded.payload_cleanup[r.1-1]?.getD [])

def byte (r : Read) : Option Int := do
  let data ← bank r.2.1
  let b ← data[r.2.2]?
  return b.toNat

theorem checked : ∀ s ∈ samples, Active s.1 ∧ byte s.1 = some s.2 := by decide +kernel

theorem bounded (r : Read) (mem : r ∈ reads) :
    Active r ∧ ∃ data, bank r.2.1 = some data ∧ r.2.2 < data.length := by
  rw [← ordered.2.1] at mem
  obtain ⟨s, hit, rfl⟩ := List.mem_map.mp mem
  obtain ⟨live, loaded⟩ := checked s hit
  simp only [byte, Option.bind_eq_bind, Option.bind_eq_some_iff] at loaded
  obtain ⟨data, allocated, _, found, _⟩ := loaded
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp found
  exact ⟨live, data, allocated, bound⟩

theorem replay :
    ∃ last steps,
      PayloadHistory.run PayloadFixture.supply 0
        (PayloadCleanup.start PayloadObserved.empty bank) inputs =
          some (last, steps, PayloadHistory.replies reports) ∧
      (TableReplay.replay HistoryTable.initial inputs).bind (fun rs =>
        trace 1 HistoryTable.initial (fun _ => []) inputs arguments rs
          (PayloadReplay.observe steps).calls) = some samples := by
  obtain ⟨last, steps, ran, seen, _⟩ := PayloadObserved.full
  refine ⟨last, steps, ran, ?_⟩
  rw [seen, TableReplay.confirmed, Option.bind_some]
  exact ordered.1

theorem before_call (r : Read) (mem : r ∈ reads) :
    ∃ mid steps rs data,
      PayloadHistory.run PayloadFixture.supply 0
        (PayloadCleanup.start PayloadObserved.empty bank) (inputs.take (r.1-1)) =
          some (mid, steps, PayloadHistory.replies rs) ∧
      ((arguments[r.1-1]?).map (fun a => a.1.1) = some r.2.1 ∨
        r.2.1 ∈ PayloadPool.names (PayloadRead.inventory mid.blocks)) ∧
      bank r.2.1 = some data ∧ r.2.2 < data.length := by
  obtain ⟨⟨_, length, _, owner⟩, data, allocated, bound⟩ := bounded r mem
  obtain ⟨mid, steps, rs, ran, _, _, inventory, _⟩ :=
    PayloadObserved.every (r.1-1) (Nat.le_trans (Nat.sub_le _ _) length)
  rw [inventory] at owner
  exact ⟨mid, steps, rs, data, ran, owner, allocated, bound⟩

-- At call 16 both owners contain "a". Replacing the stored operand by
-- the query preserves liveness, byte and offset but breaks the order.
theorem exchanged :
    reads[38]? = some (16, 11, 0) ∧ Active (16, 11, 0) ∧ Active (16, 29, 0) ∧
    byte (16, 11, 0) = some 97 ∧ byte (16, 29, 0) = some 97 ∧
    reads.set 38 (16, 29, 0) ≠ samples.map Prod.fst := by
  rw [ordered.2.1]
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``ordered
  checkNativeProofAxioms ``checked
  checkNativeProofAxioms ``bounded
  checkNativeProofAxioms ``replay
  checkNativeProofAxioms ``before_call
  checkNativeProofAxioms ``exchanged

end NativeProof.ProvenanceReads
