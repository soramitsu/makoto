import TaggedReadBytes
import TaggedWriteBytes
import TaggedControl
namespace Norito.Release.TaggedAudit
open Lean in
run_cmd do
  let fixed ← collectAxioms ``PrefixImage.releaseFixedValue
  for th in [``TaggedReadBytes.verified, ``TaggedReader.publicResults, ``TaggedWriteBytes.verified,
             ``TaggedControl.readNoneTag, ``TaggedControl.writeNoneTag] do
    for ax in ← collectAxioms th do
      unless fixed.contains ax || #[`propext,`Classical.choice,`Quot.sound].contains ax do
        throwError "unexpected tagged theorem axiom {ax}"
#print axioms TaggedReadBytes.verified
#print axioms TaggedReader.publicResults
#print axioms TaggedWriteBytes.verified
end Norito.Release.TaggedAudit
