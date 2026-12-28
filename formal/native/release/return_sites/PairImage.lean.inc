import LinkPair
import Lean
namespace Norito.Release.PairImage
open Norito.Native.Flow Norito.Release.LinkPair Norito.Release.LinkRegister
set_option maxRecDepth 65536
def sites : List Site := [@sites@]
theorem allChecked : sites.all checked = true := by decide +kernel
theorem everyPair (member : s ∈ sites) (word : (s.pc,s.word) ∈ f.code)
    (flow : eval env f.start f.finish s.word ⟨s.pc,s.depth⟩ = some es) (edge : e ∈ es)
    (top : W) (m : Machine) :
    Transition env f labels ⟨s.pc,s.depth⟩ (project top m) e (project top (execute s top m)) :=
  pairTransition s (List.all_eq_true.mp allChecked s member) word flow edge top m
example : checked @flip@ = false := by decide +kernel
example : checked @depth@ = false := by decide +kernel
open Lean in
run_cmd do
  for ax in ← collectAxioms ``everyPair do
    unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end Norito.Release.PairImage
