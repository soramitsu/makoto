@0@namespace Norito.Release.LinkCandidate
open Norito.Native.Flow Norito.Release.LinkRegister
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
def Linked (f : Routine) := f ∈ [@1@]
theorem linkedHasCertificate (linked : Linked f) : ∃ marks, Certified env f marks := by
  simp only [Linked,List.mem_cons,List.not_mem_nil,or_false] at linked
  rcases linked with @2@
@3@theorem linkedReturn (linked : Linked f) : ∃ labels, Certified env f labels ∧
    ∀ {incoming q v depth u}, Run env f labels incoming q v →
      Transition env f labels q v (.ret depth) u → depth = 0 ∧ u.reg = incoming := by
  obtain ⟨labels,cert⟩ := linkedHasCertificate linked
  exact ⟨labels,cert,fun run step => returnToCaller cert run step⟩
theorem linkedTail (linked : Linked f) : ∃ labels, Certified env f labels ∧
    ∀ {incoming q v dstPC depth u}, Run env f labels incoming q v →
      Transition env f labels q v (.tailCall dstPC depth) u → u.reg = incoming := by
  obtain ⟨labels,cert⟩ := linkedHasCertificate linked
  exact ⟨labels,cert,fun run step => tailPreservesCaller cert run step⟩
example : decode @4@ @5@ = some .save ∧ decode @6@ @5@ = none := by decide +kernel
example : decode @7@ @8@ = some .restore ∧
    decode @9@ @8@ = some .save := by decide +kernel
example : checks env f@10@ marks@10@ (@11@,@12@) = true ∧
    checks env f@10@ marks@10@ (@11@,@13@) = false := by decide +kernel
open Lean in
run_cmd do
  for th in [``linkedReturn,``linkedTail] do
    for ax in ← collectAxioms th do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end Norito.Release.LinkCandidate
