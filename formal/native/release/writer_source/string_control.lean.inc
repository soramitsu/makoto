import EncoderString
namespace Norito.Release.EncoderStringControl
open MakotoPkg.m_encoder MakotoPkg.m_payload
def before : T_Writer := ⟨.v_Compact,1,0,false,false,0⟩
def after : T_Writer := {before with f_pos:=1, f_compact_length:=true}
theorem rejected : EncoderString.signed before after [0] [0] ∧ ¬sf_write_state before after [0] [0] CHANGED := by
  simp [EncoderString.signed,sf_write_state,sf_wrote,before,after,Makoto.Seq.len]
end Norito.Release.EncoderStringControl
