import HostTypedBridgeFixture

/-! A false callee postcondition cannot be hidden by an omitted
    branch, a vacuous declaration model or a caller-only check. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Fanout.Demo
open Schema Raw Full Raw.Full.Goal Machine.VC Sequence
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript (Row)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 65536
open Ranked.LexRank Ranked.LexRank.Fixture

def key (i : Nat) : Var := ⟨i,.Int .U8,.version i 0⟩
def v (i : Nat) := Term.var (key i).name
def badRow : Obligation :=
  ⟨some 0,.postcondition,[key 0,key 1,key 2],
    [(v 0).range .U8,(v 1).range .U8,(v 2).range .U8,.bin .eq (v 2) (.int 37)],
    .bin .eq (v 2) (.int 38)⟩

theorem changed : Goal.goals wrong (triple "38") = some [badRow] := by cbv

theorem falseReturn [Meaning] : ¬ badRow.Valid wrong := by
  intro valid
  let ρ : Valuation := fun _ => .int 37
  have fit : ∀ x ∈ badRow.binders, Fit wrong false x.ty (ρ x.name) := by
    intro x inside
    simp only [badRow,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl | rfl | rfl <;> apply Fit.int <;> intro bad <;> contradiction
  have facts : ∀ h ∈ badRow.hyps, h.holds wrong ρ := by
    intro h inside
    simp only [badRow,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl
    · exact rangeHolds.mpr (by decide : Data.inRange .U8 37 = true)
    · exact rangeHolds.mpr (by decide : Data.inRange .U8 37 = true)
    · exact rangeHolds.mpr (by decide : Data.inRange .U8 37 = true)
    exact Term.holdsEq.mpr rfl
  have hit := valid ρ fit facts
  change (Term.bin .eq (v 2) (.int 38)).holds wrong ρ at hit
  exact (by decide : (37 : Int) ≠ 38) (congrArg Image.num (Term.holdsEq.mp hit))

theorem impossible (t : Packet) : ¬ Discharged.Valid wrong t := by
  intro valid
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  have eqs : Raw.Full.Goal.Follows wrong (inferInstance : Meaning) := by
    intro i g xs idx
    change ([] : List SpecFn)[i]? = some g at idx
    contradiction
  have rows := Split.original (valid _ eqs) (fun _ => true) 2 rfl
    (triple "38") [badRow] rfl rfl changed
  exact falseReturn (rows badRow List.mem_cons_self)

theorem refused {bs : List UInt8} (read : decodeAll bs = some wrong)
    (depth budget fuel n : Nat) : Fanout.answer bs depth budget fuel n = none := by
  cases hit : Fanout.answer bs depth budget fuel n with
  | none => rfl
  | some pair =>
    obtain ⟨p,t,ids⟩ := pair
    obtain ⟨program,goals⟩ := Fanout.answered.mp hit
    obtain ⟨_,old,_⟩ := Fanout.accepted.mp program
    have originalRead := (Generated.Automatic.accepted.mp old).1
    rw [read] at originalRead
    obtain rfl := Option.some.inj originalRead
    exact False.elim (impossible t ((Fanout.source program).2.2.2.1.mp (Fanout.proof goals)))

#print axioms changed
#print axioms falseReturn
#print axioms impossible
#print axioms refused
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Fanout.Demo
