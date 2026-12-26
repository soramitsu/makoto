import DataGuarded

/-! Regression controls for the guarded addition rule. -/
namespace Makoto.S1.Raw.Full.Goal.Package.Guarded.Cases
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2000000

private def x : Var := ⟨0,.Int .U8,.version 0 0⟩
private def flag : Var := ⟨1,.Bool,.version 1 0⟩
private def a := Term.var x.name
private def b := Term.var flag.name
private def tested (k : Int) := b.eq (.test false (a.eq (.int k)))
private def plus (k : Int) := (Term.bin .add a (.int k)).range .U8
private def q : Obligation :=
  ⟨some 6,.overflow,[x,flag],[a.range .U8,tested 255,b.eq .no],plus 1⟩

theorem accepted : validStep q = true := by cbv

theorem refused :
    validStep {q with hyps := [tested 255,b.eq .no]} = false ∧
    validStep {q with hyps := [a.range .U8,b.eq .no]} = false ∧
    validStep {q with hyps := [a.range .U8,tested 254,b.eq .no]} = false ∧
    validStep {q with hyps := [a.range .U8,tested 255,b.eq .yes]} = false ∧
    validStep {q with binders := [flag]} = false ∧
    validStep {q with claim := plus 2} = false ∧
    validStep {q with claim := .bin .or (a.eq (.int 255)) (a.eq (.int 256))} = false := by
  cbv

#print axioms accepted
#print axioms refused
end Makoto.S1.Raw.Full.Goal.Package.Guarded.Cases
