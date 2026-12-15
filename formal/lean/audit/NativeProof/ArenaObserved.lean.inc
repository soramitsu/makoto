import ArenaRecord
import ArenaSnapshot
import ArenaRelocate
import PayloadInterleave

/-!
Recover the occupied bytes and the projected key and value releases
for every direct table prefix. The captured addresses are normalized
to an aligned slab beginning at 384. The same checks hold at every
higher aligned placement that fits in the address space.
-/
namespace NativeProof.ArenaObserved
open Arena (Block Event empty run)
open ArenaRecord (calls cleanup)
open ArenaTrace (action plan exits)
open ArenaSnapshot (OnlyFrees Snapshot)
open ArenaRelocate (fits shift)

def payload (e : Event) : Option Nat :=
  match e with
  | .grant _ => none
  | .free b => if b.size < 48 then some b.serial else none

theorem projection :
    cleanup.map (List.filterMap payload) = PayloadReplay.recorded.payload_cleanup ∧
    ∀ stop ∈ cleanup, OnlyFrees stop := by decide +kernel

def base : Event → Nat
  | .grant b | .free b => b.base

theorem placement :
    (∀ e ∈ calls.flatten ++ cleanup.flatten, 384 ≤ base e ∧ base e % 384 = 0) ∧
    fits (calls.flatten ++ cleanup.flatten) := by decide +kernel

def grants : List Block := calls.flatten.filterMap (fun e => match e with
  | .grant b => some b
  | .free _ => none)

-- Look backwards for the most recent lifetime at the same base.
private def transfers (prior : List Block) : List Block → List (Nat × Nat)
  | [] => []
  | b :: bs =>
    let rest := transfers (b :: prior) bs
    match prior.find? (fun a => a.base == b.base) with
    | none => rest
    | some a => if decide (a.size < 48) == decide (b.size < 48) then rest
                else (a.serial, b.serial) :: rest

theorem reuse :
    grants.length = 50 ∧ (grants.map Block.base).eraseDups.length = 18 ∧
    transfers [] grants = [(1, 2), (13, 17), (16, 22), (21, 29)] := by decide +kernel

abbrev pre (k : Nat) := (calls.take k).flatten

private theorem bounded {k : Nat} {stop : List Event} (atStop : cleanup[k]? = some stop) :
    fits (pre k ++ stop) := by
  intro e mem
  apply placement.2 e
  rcases List.mem_append.mp mem with earlier | endEvent
  · obtain ⟨group, old, hit⟩ := List.mem_flatten.mp earlier
    exact List.mem_append_left _ (List.mem_flatten.mpr ⟨group, List.mem_of_mem_take old, hit⟩)
  · exact List.mem_append_right _ (List.mem_flatten.mpr ⟨stop, List.mem_of_getElem? atStop, endEvent⟩)

theorem every (k : Nat) (le : k ≤ 35) :
    ∃ stop n s, cleanup[k]? = some stop ∧ Snapshot (pre k) stop s ∧
      (calls.take k).map (List.map action) = plan.take k ∧
      exits[k]? = some (stop.map action) ∧
      run empty (pre k ++ stop) = some ⟨n, []⟩ ∧
      ArenaBytes.allowed ArenaBytes.blank (pre k ++ stop) ∧
      (pre k ++ stop).foldl ArenaBytes.applyEvent ArenaBytes.blank = ArenaBytes.blank := by
  obtain ⟨stop, n, atStop, done⟩ :=
    ArenaTrace.stopping ArenaRecord.accepted k (by rw [ArenaRecord.lengths.1]; exact le)
  have clean := projection.2 stop (List.mem_of_getElem? atStop)
  obtain ⟨s, snap, _⟩ := ArenaSnapshot.before clean done
  obtain ⟨issued, freed⟩ := ArenaTrace.signatures ArenaRecord.signature atStop
  exact ⟨stop, n, s, atStop, snap, issued, freed, done, ArenaBytes.closed done⟩

theorem relocated (k : Nat) (le : k ≤ 35) (delta : Nat)
    (aligned : delta % 8 = 0) (bound : delta + 31104 ≤ 2^64) :
    ∃ stop n, cleanup[k]? = some stop ∧
      run empty ((pre k ++ stop).map (shift delta)) = some ⟨n, []⟩ ∧
      ArenaBytes.allowed ArenaBytes.blank ((pre k ++ stop).map (shift delta)) ∧
      ((pre k ++ stop).map (shift delta)).foldl ArenaBytes.applyEvent ArenaBytes.blank = ArenaBytes.blank := by
  obtain ⟨stop, n, _, atStop, _, _, _, done, _⟩ := every k le
  have shifted := ArenaRelocate.closed done (bounded atStop) delta aligned bound
  exact ⟨stop, n, atStop, shifted, ArenaBytes.closed shifted⟩

-- The model uses separate namespaces for bucket and payload names.
-- On the recorded calls its payload releases coincide with the
-- payload subsequence extracted by size from the common arena.
theorem callbacks (k : Nat) (le : k ≤ 35) :
    ∃ stop s mid preSteps rs trace, cleanup[k]? = some stop ∧ Snapshot (pre k) stop s ∧
      PayloadHistory.run PayloadFixture.supply 0
        (PayloadCleanup.start PayloadObserved.empty PayloadFixture.bank)
        (TableReplay.inputs.take k) = some (mid, preSteps, PayloadHistory.replies rs) ∧
      TableReplay.replay HistoryTable.initial (TableReplay.inputs.take k) = some rs ∧
      DropC.run DropC.program mid.blocks mid.buckets = some (PayloadObserved.empty, trace) ∧
      stop.filterMap payload = PayloadPool.names (trace.flatMap PayloadRead.release) := by
  obtain ⟨stop, _, s, whereStop, snap, _⟩ := every k le
  have bound : k ≤ TableReplay.inputs.length := by
    rw [show TableReplay.inputs.length = 35 by decide +kernel]
    exact le
  obtain ⟨mid, steps, rs, trace, ran, replayed, dropped, _, ids⟩ := PayloadInterleave.every k bound
  rw [← projection.1, List.getElem?_map, whereStop, Option.map_some, Option.some.injEq] at ids
  exact ⟨stop, s, mid, steps, rs, trace, whereStop, snap, ran, replayed, dropped, ids⟩

run_cmd do
  checkNativeProofAxioms ``projection
  checkNativeProofAxioms ``placement
  checkNativeProofAxioms ``reuse
  checkNativeProofAxioms ``every
  checkNativeProofAxioms ``relocated
  checkNativeProofAxioms ``callbacks

end NativeProof.ArenaObserved
