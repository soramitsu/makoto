import TextAssignResult
namespace Norito.Release.TextAssignControl
SIGNED_POST
theorem changedLimit (before after : MakotoPkg.m_text.T_Text) (input : List Int)
    (maxSize : Makoto.Seq.len input = 65535) :
    ¬signedPost before after input true := by
  intro bad
  have impossible := (bad.1.mp rfl).1
  omega
/-- The source accepts a maximal object filled with ASCII NULs. Lowering the
    public size bound by one rejects this very same assignment. -/
theorem maximumASCII (before : MakotoPkg.m_text.T_Text) :
    let input := List.replicate 65535 (0 : Int)
    let after : MakotoPkg.m_text.T_Text := ⟨input,65535⟩
    TextAssignResult.signedPost before after input true ∧ ¬signedPost before after input true := by
  let xs := List.replicate 65535 (0 : SpanHeap.Byte)
  let input := List.replicate 65535 (0 : Int)
  have rep (n : Nat) : Utf8Pack.source (List.replicate n (0 : SpanHeap.Byte)) = List.replicate n (0 : Int) := by
    simp [Utf8Pack.source]
  have repr : Utf8Pack.source xs = input := rep _
  have length : Makoto.Seq.len input = 65535 := Makoto.Seq.len_replicate ..
  have clear : ∀ i : Int, 0 ≤ i ∧ i < Makoto.Seq.len (Utf8Pack.source xs) →
        Makoto.Seq.get (Utf8Pack.source xs) i < 128 := by
    rw [repr,length]
    intro i hi
    rw [Makoto.Seq.get_replicate _ _ hi.1 hi.2]
    decide
  have accepted := TextAssignResult.ascii xs clear
  rw [repr] at accepted
  have whole (n : Nat) : Makoto.Seq.subrange (List.replicate n (0 : Int)) 0 n = List.replicate n (0 : Int) := by
    simp [Makoto.Seq.subrange]
  have full : Makoto.Seq.subrange input 0 65535 = input := whole 65535
  dsimp only
  refine ⟨⟨?_,fun _ => rfl,?_,?_⟩,changedLimit _ _ input length⟩
  · exact ⟨fun _ => ⟨by change Makoto.Seq.len input≤65535;omega,accepted⟩,fun _ => rfl⟩
  · intro two; change Makoto.Seq.len input=2 at two; omega
  · exact ⟨⟨length.symm,by change 65535≤Makoto.Seq.len input;omega⟩,full⟩
end Norito.Release.TextAssignControl
