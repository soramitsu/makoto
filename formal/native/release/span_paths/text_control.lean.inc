import TextWriter
namespace TextWriteControl
SIGNED
theorem wrongCapacityRefused (bytes : List Int) :
    Norito.Release.TextWriter.signedPost [] [] 0 0 .v_Fixed ⟨bytes,0⟩ false ∧
    ¬signedPost [] [] 0 0 .v_Fixed ⟨bytes,0⟩ false := by
  simp [signedPost,Norito.Release.TextWriter.signedPost,Makoto.Seq.len]
end TextWriteControl
