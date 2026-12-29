import EncoderStart
namespace Norito.Release.StartSourceControl
open MakotoPkg.m_payload MakotoPkg.m_encoder
CHANGED_START
theorem changedMinimum : ¬signed .v_Compact 8 (EncoderStart.initialized .v_Compact 1 8) := by
  intro claim
  have range := claim.2.2.2.1
  change (40 : Int)=0 ∨ (40 : Int)≥41 at range
  omega
end Norito.Release.StartSourceControl
