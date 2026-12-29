import HostMixedReceiptTests

/-! Each successful test specifies the truth value it proves. Unknown
    tests fail in both polarities. Implication may use a refuted guard
    or a proved conclusion. A quantified body starts with no aliases. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Consequences

def blank : Store := []

theorem vacant {ρ : Valuation} : Known blank ρ := by
  intro x y h
  contradiction

def check (s : Store) (w : Bool) : Term → Bool
  | .prop b => b == w
  | .not a => check s (!w) a
  | .bin .and a b =>
    if w then check s true a && check s true b else check s false a || check s false b
  | .bin .or a b =>
    if w then check s true a || check s true b else check s false a && check s false b
  | .bin .imp a b =>
    if w then check s false a || check s true b else check s true a && check s false b
  | .bin .iff a b =>
    (check s true a && check s w b) || (check s false a && check s (!w) b)
  | .bin op a b => atom s a b w op
  | .all _ _ a => w && check blank true a
  | _ => false

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {s : Store}

theorem checked (known : Known s ρ) {w : Bool} {t : Term} (ok : check s w t = true) :
    t.holds p ρ ↔ w = true := by
  induction t generalizing s ρ w <;> try contradiction
  case prop => simp [check] at ok; simp [ok]
  case not a ih =>
    have result := ih known ok
    cases w <;> simp_all
  case all x ty t ih =>
    obtain ⟨rfl,yes⟩ := Bool.and_eq_true _ _ |>.mp ok
    simp only [Term.holdsAll,iff_true]
    intro d _
    exact (ih vacant yes).mpr rfl
  case bin op a b ih jh =>
    cases op <;> try exact tested known ok
    all_goals
      have pa := @ih ρ s known
      have pb := @jh ρ s known
      cases w <;> simp [check] at ok ⊢ <;> grind

end Receipts.Consequences

#print axioms Receipts.Consequences.vacant
#print axioms Receipts.Consequences.checked
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
