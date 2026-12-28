import PhysicalCalls
import StoreWriteback
namespace Norito.Release.WritebackImage
open Norito.Native.Flow Norito.Release.LinkCandidate Norito.Release.PhysicalCalls
open Norito.Release.CallFrames Norito.Release.StoreWriteback
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
def safe (f : Routine) := f.code.all (fun x => checkedWord x.2) = true
@proofs@def checked : List {f : Routine // safe f} := [@kept@]
theorem same : frames.map Entry.f = checked.map Subtype.val := rfl
theorem atStore {a : Entry env} (own : inImage a) (fetch : (pc,w) ∈ a.f.code) :
    checkedWord w = true := by
  have member : a.f ∈ frames.map Entry.f := List.mem_map_of_mem own
  rw [same] at member
  obtain ⟨row,_,eq⟩ := List.mem_map.mp member
  rw [←eq] at fetch
  exact List.all_eq_true.mp row.property (pc,w) fetch
#print axioms atStore
end Norito.Release.WritebackImage
