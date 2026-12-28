import TaggedSigned
CHANGED
namespace Norito.Release.TaggedControl
open MakotoPkg.m_payload Makoto.Seq
theorem readNoneTag :
    TaggedSigned.read_option [0] 0 1 0 1 1 false true true ∧
    ¬TaggedMutated.read_option [0] 0 1 0 1 1 false true true := by
  simp [TaggedSigned.read_option,TaggedMutated.read_option,len,Makoto.Seq.get]
theorem writeNoneTag :
    TaggedSigned.write_option [9] [0] [] 0 1 false false true ∧
    ¬TaggedMutated.write_option [9] [0] [] 0 1 false false true := by
  simp [TaggedSigned.write_option,TaggedMutated.write_option,sf_wrote,len,Makoto.Seq.get]
  omega
end Norito.Release.TaggedControl
