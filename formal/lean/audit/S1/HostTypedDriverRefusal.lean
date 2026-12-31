import HostTypedDriverExecution

/-! Change the return instruction alone. The decoded obligations
    still have their original preconditions, the rank still passes,
    and the true branch now contradicts the defining equations. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Driver.Selection
open Schema LexRank.Fixture
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated.Groups.Replay
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

theorem changed : generate (program "0") = some (packetFor 0) := by cbv

theorem counterexample :
    Follows (program "0") (Groups.model (program "0") scheme) ∧
    ¬ Generated.AllGoals (program "0") (packetFor 0) := by
  letI : Meaning := Groups.model (program "0") scheme
  have eqs := (Groups.interpreted (ordered "0")).1
  refine ⟨eqs,?_⟩
  intro all
  let ρ : Valuation := fun _ => .bool true
  have claim := all _ eqs (.obligation (goal 1 true 0))
    (by rw [publishedExactly]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hit := claim ρ (by
    intro v mem
    obtain rfl := List.mem_singleton.mp mem
    exact .bool) (by
    intro h mem
    obtain rfl := List.mem_singleton.mp mem
    rfl)
  have sel : sample.val (program "0") ρ = .int 1 := by
    rw [sample,Term.valIte,if_pos (by rfl),Term.valInt]
  change (Term.bin .eq (.int 0) (twice sample sample)).holds (program "0") ρ at hit
  simp only [Term.holdsEq,Term.valInt,twice,Term.valApp,Term.valCons,Term.valNil,
    Image.childrenNode,sel] at hit
  have predicted := called eqs true
  change Meaning.value 0 [.int 1,.int 1] = .int 1 at predicted
  rw [predicted] at hit
  exact (by decide : (0 : Int) ≠ 1) (congrArg Image.num hit)

theorem rejected {bs : List UInt8} (bad : decodeAll bs = some (program "0"))
    (u : Groups.Scheme) (d n : Nat) : Generated.Groups.Replay.verify bs u d n = none := by
  cases pass : Generated.Groups.Replay.verify bs u d n with
  | none => rfl
  | some pair =>
    obtain ⟨p,t⟩ := pair
    have readBack := (Generated.Groups.accepted.mp (Generated.Groups.inspected.mp
      (Generated.Groups.Replay.verified.mp pass).1).1).1
    rw [bad] at readBack
    obtain rfl := Option.some.inj readBack
    have gen := (Generated.Groups.Replay.source pass).2.1
    rw [changed] at gen
    obtain rfl := Option.some.inj gen
    exact False.elim (counterexample.2 (Generated.Groups.Replay.discharged pass))

#print axioms changed
#print axioms counterexample
#print axioms rejected
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Driver.Selection
