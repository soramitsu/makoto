import EncoderSealResult
CHANGED_CALLEE
end ChangedFrameSeal
namespace Norito.Release.SealControls
CHANGED_POST
open SealDispatch EncoderSealResult
theorem wrongNoneCursor : SealWriterRefusal.returned 100 16 45 3 0 = 0 ∧
    ChangedFrameSeal.returned 100 16 45 3 0 = 1 := by decide +kernel
def s : MakotoPkg.m_encoder.T_Writer := ⟨.v_Fixed,1,40,false,false,2^64-1⟩
theorem minimumFrame : EncoderSealResult.signedPost s [] (List.replicate 40 0) (some 40) ∧
    ¬signedPost s [] (List.replicate 40 0) (some 40) := by
  simp only [signedPost,EncoderSealResult.signedPost,s,Makoto.Seq.len,List.length_replicate]; decide +kernel
