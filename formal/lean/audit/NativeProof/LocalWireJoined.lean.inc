import LocalWireSharedShape
import LocalWireLookupShape

/-!
Run the reader given only the log identity and the observed bytes.
At the checked inputs these are the unique two byte strings for the
process-local rows, even if the alternative input has a different shape.
-/
namespace NativeProof.LocalWireJoined
open LocalWire (Rows bytes fields)
open LocalWireLookup (marker fromShared lookup)
open LocalWireTransfer (transfer)
open LocalWireShape (Channel Shaped read)

theorem canonical {c : Channel} {raw : List Nat} {rs : Rows} (h : read c raw = some rs) :
    raw = LocalFrame.render (fields rs) := by
  obtain ⟨ls, parsed, typed⟩ := Option.bind_eq_some_iff.mp h
  have got : LocalWireReader.decode (ls.map (LocalWireShape.infer c)) raw = some rs := by
    rwa [LocalWireReader.decode, parsed, Option.bind_some]
  exact (LocalWireReader.decode_iff.mp got).2.1

theorem unique {c : Channel} {rs : Rows} {ns : List Nat} (shape : Shaped c rs)
    (seen : LocalWireReader.decode (LocalWireReader.schema rs) (bytes ns) = some rs)
    (raw : List Nat) : read c raw = some rs ↔ raw = bytes ns := by
  obtain ⟨_, eq, ok⟩ := LocalWireReader.decode_iff.mp seen
  constructor
  · exact fun h => (canonical h).trans eq.symm
  · intro same
    rw [same]
    apply LocalWireShape.recover _ shape seen
    refine ⟨LocalFrame.read_iff.mpr ⟨eq, LocalWire.framed ok⟩, ?_⟩
    intro r hr a ha
    have fits := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok r hr)
    exact LocalWire.typed a (List.all_eq_true.mp fits.2 a ha)

def Verified (ns ls : List Nat) (sharedLog lookupLog : Option Rows) :=
  ∃ ms rs, sharedLog = some ms ∧ lookupLog = some rs ∧
    (∀ raw, read .shared raw = some ms ↔ raw = bytes ns) ∧
    (∀ raw, read .lookup raw = some rs ↔ raw = bytes ls) ∧
    ms.length = 1523 ∧ rs.length = 379 ∧
    (ms.filterMap fromShared).map some = rs.map marker

theorem verify {ns ls : List Nat} {hs : List HeaderTrace.Capture}
    {xs : List LocalPorts.Samples} {ts : List LocalPorts.Data} {fs : List (List ReleaseSite.Sample)}
    {frames : List PlainTrace.Frame}
    (h : ∃ ms rs, transfer hs xs ts fs = some ms ∧ lookup frames xs = some rs ∧
      LocalWireReader.decode (LocalWireReader.schema ms) (bytes ns) = some ms ∧
      LocalWireReader.decode (LocalWireReader.schema rs) (bytes ls) = some rs ∧
      ms.length = 1523 ∧ rs.length = 379 ∧
      (ms.filterMap fromShared).map some = rs.map marker) :
    Verified ns ls (transfer hs xs ts fs) (lookup frames xs) := by
  obtain ⟨ms,rs,shared,queries,first,second,joined⟩ := h
  exact ⟨ms,rs,shared,queries,unique (LocalWireShape.sharedShape shared) first,
    unique (LocalWireShape.lookupShape queries) second,joined⟩

run_cmd do
  checkNativeProofAxioms ``canonical
  checkNativeProofAxioms ``unique
  checkNativeProofAxioms ``verify

end NativeProof.LocalWireJoined
