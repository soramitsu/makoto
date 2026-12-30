import HostMixedReceiptAbsent
import HostMixedReceiptIndexed

/-! Extend the arithmetic environment after a known absent option.
    Its tag is false. The integer payload is unused, so the extension
    chooses zero. Preserve all earlier free and bound variables. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Absence

def flag (n : Nat) : Var := ⟨n,.Bool,.result⟩
def payload (n : Nat) : Var := ⟨n+1,.MathInt,.result⟩

def mark (g : Obligation) : Obligation :=
  let n := Indexed.next g
  let off := Term.not (.bin .eq (.var (flag n).name) Term.yes)
  {g with binders := g.binders ++ [flag n,payload n], hyps := g.hyps ++ [off]}

def extend (ρ : Valuation) (n : Nat) : Valuation :=
  (ρ.with (flag n).name (.bool false)).with (payload n).name (.int 0)

theorem agrees {ρ : Valuation} {n : Nat} : Agree n ρ (extend ρ n) := by
  refine ⟨?_,fun _ => by simp [extend,Valuation.with,Var.name,flag,payload]⟩
  intro i t lo
  have a : Raw.Full.Goal.Name.free i t ≠ (flag n).name := by
    simp [Var.name,flag,show i ≠ n by omega]
  have b : Raw.Full.Goal.Name.free i t ≠ (payload n).name := by
    simp [Var.name,payload,show i ≠ n + 1 by omega]
  simp only [extend,Valuation.with,if_neg a,if_neg b]

theorem marked [Meaning] {p : Schema.Program} {g : Obligation} (safe : Fields.safe (Indexed.next g) g = true)
    (yes : (mark g).Valid p) : g.Valid p := by
  intro ρ typed facts
  simp only [Fields.safe,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at safe
  obtain ⟨⟨bound,claim⟩,hyps⟩ := safe
  have same := agrees (ρ := ρ) (n := Indexed.next g)
  apply (Term.sameHolds claim same).mpr
  apply yes
  · intro v mem
    rcases List.mem_append.mp mem with old | fresh
    · rw [Var.name,← same.1 _ _ (bound _ old)]
      exact typed _ old
    simp only [List.mem_cons,List.not_mem_nil,or_false] at fresh
    rcases fresh with rfl | rfl
    · simp [extend,Valuation.with,Var.name,flag,payload]
      exact .bool
    simp [extend,Valuation.with,Var.name,payload]
    exact .math
  · intro t mem
    rcases List.mem_append.mp mem with old | tag
    · exact (Term.sameHolds (hyps _ old) same).mp (facts _ old)
    cases List.mem_singleton.mp tag
    simp [extend,Valuation.with,Var.name,flag,payload,Term.yes,Image.bool]

end Receipts.Absence

#print axioms Receipts.Absence.agrees
#print axioms Receipts.Absence.marked
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
