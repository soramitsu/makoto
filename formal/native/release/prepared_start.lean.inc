import EncoderStart
namespace Norito.Release.PreparedStart
open SpanHeap

/-- The benchmark Core forwards the initialized Compact writer, output loan and prevalidated Text object. -/
theorem writeText (heap : Heap) (dst cap src alignment : W)
    (mapped : dst.toNat+cap.toNat<2^64 ∧ src.toNat+65544<2^64)
    (separate : src.toNat+65544≤dst.toNat ∨ dst.toNat+cap.toNat≤src.toNat) :
    let first := EncoderStart.initialized .v_Compact 1 alignment
    let pos := EncoderStart.cursor 1 alignment
    let r := TextWriter.machine heap dst cap pos src (TextWriter.usedWord heap src) .v_Compact
    let bits := EncoderText.row first r.ok
    let result := if EncoderText.called bits then r.after else heap
    StartBits.native 1 alignment = (true,EncoderStart.record first) ∧
    EncoderStart.signed .v_Compact alignment.toNat first ∧
    EncoderText.signed first (EncoderText.writer first bits r.next.toNat) (view heap dst cap) (view result dst cap) ∧
    (pos=0 → result=heap) ∧
    (pos≠0 → result=r.after ∧ TextWriter.signedPost (view heap dst cap) (view result dst cap)
      pos.toNat r.next.toNat .v_Compact (TextWriter.value heap src) r.ok) := by
  obtain ⟨bytes,start,wrote,_,skipped,called⟩ := EncoderStart.writeText heap dst cap src .v_Compact 1 alignment rfl mapped separate
  exact ⟨bytes,start,wrote,skipped,called⟩
#print axioms writeText
end Norito.Release.PreparedStart
