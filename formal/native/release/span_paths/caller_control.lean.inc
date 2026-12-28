import SpanCaller
namespace SpanCallerControl
SIGNED
theorem fieldFailure : ¬write_field [0] [0] [] 0 0 .v_Fixed false := by
  simp [write_field,MakotoPkg.m_payload.sf_field_size,MakotoPkg.m_payload.sf_groups,Makoto.Seq.len]
theorem bytesFailure : ¬write_bytes [0] [0] [] 0 0 .v_Compact false := by
  simp [write_bytes,MakotoPkg.m_payload.sf_field_size,MakotoPkg.m_payload.sf_groups,Makoto.Seq.len]
end SpanCallerControl
