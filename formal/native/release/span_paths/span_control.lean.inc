import SpanWriter
namespace SpanWriterControl
SIGNED
theorem changedFailureRejected : ¬signedPost [] [] [] 0 0 false false := by
  simp [signedPost,MakotoPkg.m_payload.sf_field_size,Makoto.Seq.len]
end SpanWriterControl
