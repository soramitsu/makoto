import ProvenanceOrder
import ProvenanceGrowth

/-!
A call can transiently own its arguments, the previous contents of all
four buckets and a newly granted replacement buffer. The caller and
callee release precisely the excess. Future arguments do not need
physical storage during this call.
-/
namespace NativeProof.ProvenanceBalance
open ProvenanceOwners (Owner payloads payloads_append buckets live)
open ProvenanceGrowth (grants retired)
open ProvenanceOrder (width)
open PayloadInput (args)
open PayloadRead (inventory)
open PayloadCall (State Valid)
open TableReplay (Input capture)
open HistoryTable (keyOK)
open TableABI (Stored Supplied)
open GrowHeap (Heap)

private theorem shuffle (a b c d : List Owner) :
    ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  rw [List.append_assoc, List.append_assoc]
  exact (List.perm_append_comm_assoc b c d).append_left a

variable {bank : Heap} {s next : State} {t : HistoryTable.TableState}
  {x : Input} {d : TableHeap.Data} {n : Nat} {l : PayloadFlow.Log} {old : Option GetAllocation.Bytes}
  {later : List PayloadC.Raw} {r : HistoryTable.TableRun}

theorem extent {ds : List PayloadC.Raw} (stored : ∀ d ∈ ds, ∃ v, Stored bank v d)
    (a : Owner) (mem : a ∈ payloads ds) :
    0 < width bank a ∧ width bank a ≤ ByteReserve.limit := by
  obtain ⟨p, hit, rfl⟩ := List.mem_map.mp mem
  obtain ⟨raw, found, named⟩ := List.mem_filterMap.mp hit
  obtain ⟨_, q, len, cap, rfl, fit, _, limit, state⟩ := stored raw found
  rw [PayloadC.name fit limit] at named
  rcases state with ⟨empty, _⟩ | ⟨pos, _, bytes, ptr, size, _⟩
  · simp [empty] at named
  · rw [if_neg pos, Option.some.injEq] at named
    subst p
    rw [width, ptr, Option.getD_some, size]
    exact ⟨Nat.pos_of_ne_zero pos, limit⟩

theorem transfer (before : Valid bank n s t (args x d ++ later))
    (valid : keyOK x.key) (key : Stored bank x.key d.key) (data : Supplied bank x d)
    (done : PayloadCall.call s x d n = some (next, l, old))
    (invoked : TableC.invoke t x.key x.value (decide (x.failAt = 1)) = some r)
    (predicted : PayloadPredict.next t (PayloadBalance.view s.blocks) x d =
      (PayloadBalance.view next.blocks, l)) :
    let created := payloads (args x d) ++ grants n (capture r)
    let released := retired s.blocks x (capture r) ++ payloads l.releases
    (live s.blocks ++ created).Nodup ∧
    (live s.blocks ++ created).Perm (released ++ live next.blocks) ∧
    ∀ a ∈ created, 0 < width bank a ∧ width bank a ≤ ByteReserve.limit := by
  obtain ⟨change, separate⟩ := ProvenanceGrowth.transition before valid key data done invoked
  have sizes := ProvenanceGrowth.extent before valid key data done invoked
  have unique := before.owns.distinct
  rw [← List.append_assoc, PayloadPool.names, List.filterMap_append] at unique
  have distinct : (payloads (inventory s.blocks ++ args x d)).Nodup :=
    List.pairwise_map.mpr ((List.nodup_append.mp unique).1.imp
      (fun ne eq => ne (Owner.payload.inj eq)))
  have split := shuffle (payloads (inventory s.blocks)) (buckets s.blocks)
    (payloads (args x d)) (grants n (capture r))
  rw [← payloads_append] at split
  dsimp only
  refine ⟨split.symm.nodup (List.nodup_append.mpr ⟨distinct, separate, ?_⟩), split.trans ?_, ?_⟩
  · intro a ha b hb eq
    subst b
    rcases List.mem_append.mp hb with prior | granted
    · exact ProvenanceOwners.payload_disjoint _ _ _ ha prior
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, clash, _⟩ := sizes _ granted
    contradiction
  · have movement := List.perm_append_comm.trans (PayloadBalance.partition before.covers predicted)
    have pay := (movement.filterMap PayloadC.owner).map Owner.payload
    change (payloads _).Perm (payloads (l.releases ++ inventory next.blocks)) at pay
    rw [payloads_append l.releases] at pay
    refine (pay.append change).trans ?_
    simp only [live, List.append_assoc]
    exact ((List.perm_append_comm_assoc _ _ _).append_left _).trans
      (List.perm_append_comm_assoc _ _ _)
  · intro a hit
    rcases List.mem_append.mp hit with argument | granted
    · exact extent (fun raw h => before.owns.stored raw
        (List.mem_append_right _ (List.mem_append_left _ h))) a argument
    · obtain ⟨size, rfl, ok⟩ := sizes _ granted
      exact ok

run_cmd do
  checkNativeProofAxioms ``extent
  checkNativeProofAxioms ``transfer

end NativeProof.ProvenanceBalance
