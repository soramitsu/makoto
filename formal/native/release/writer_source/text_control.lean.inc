import EncoderText
namespace EncoderTextControl
open MakotoPkg.m_encoder MakotoPkg.m_payload
def initial : T_Writer := ⟨.v_Compact,1,0,false,false,0⟩
def finalState : T_Writer := {initial with f_pos := 1, f_compact_length := true}
theorem lengthFlag : Norito.Release.EncoderText.signed initial finalState [0] [0] ∧
    ¬sf_write_state initial finalState [0] [0] CHANGED := by
  simp [Norito.Release.EncoderText.signed,sf_write_state,sf_wrote,initial,finalState,Makoto.Seq.len]
end EncoderTextControl
