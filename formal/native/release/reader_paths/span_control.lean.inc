CHANGED
namespace Norito.Release.SpanReadControls
open MakotoPkg.m_payload

theorem emptyInput : ∀ mode, SpanRead.getSpan [] 0 1 mode=none := by
  intro mode
  simp [SpanRead.getSpan,PrefixResult.getPrefix]

theorem rejected :
    ¬SpanReadMutant.spanPost [] 0 1 0 0 false false ∧
    ¬SpanReadMutant.fieldPost [] 0 1 0 0 1 false ∧
    ¬SpanReadMutant.bytesPost [] 0 1 0 0 1 false := by
  simp [SpanReadMutant.spanPost,SpanReadMutant.fieldPost,SpanReadMutant.bytesPost,sf_has_prefix,Makoto.Seq.len]

end Norito.Release.SpanReadControls
