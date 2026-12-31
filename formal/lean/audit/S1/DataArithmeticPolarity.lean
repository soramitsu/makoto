import DataArithmeticProjection

/-! Treat each comparison in its own polarity. An unsupported
    expression supplies no evidence for either side of an equivalence. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def contrast (flag : Bool) (t : Term) : Term :=
  if flag then t else
    match t with
    | .bin .le a b => .bin .lt b a
    | .bin .lt a b => .bin .le b a
    | .bin .ge a b => .bin .lt a b
    | .bin .gt a b => .bin .le a b
    | .bin .eq a b => .bin .ne a b
    | .bin .ne a b => .bin .eq a b
    | u => .not u

def decideAtom (es : Edges) (n : Nat) (flag : Bool) (t : Term) :=
  Receipts.Consequences.check [] flag t || formula es n (contrast flag t)

def boolean (es : Edges) (n : Nat) (flag : Bool) : Term → Bool
  | .not a => boolean es n (!flag) a
  | .bin .and a b =>
    if flag then boolean es n true a && boolean es n true b
    else boolean es n false a || boolean es n false b
  | .bin .or a b =>
    if flag then boolean es n true a || boolean es n true b
    else boolean es n false a && boolean es n false b
  | .bin .imp a b =>
    if flag then boolean es n false a || boolean es n true b
    else boolean es n true a && boolean es n false b
  | .bin .iff a b =>
    (boolean es n true a && boolean es n flag b) ||
    (boolean es n false a && boolean es n (!flag) b)
  | t => decideAtom es n flag t

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {t : Term} {es : Edges}
    {n : Nat} {flag : Bool}

theorem contrasted (yes : (contrast flag t).holds p ρ) : t.holds p ρ ↔ flag = true := by
  cases flag with
  | true => exact ⟨fun _ => rfl, fun _ => yes⟩
  | false =>
    simp only [Bool.false_eq_true,iff_false]
    unfold contrast at yes
    simp only [Bool.false_eq_true,if_false] at yes
    split at yes <;> simp at yes ⊢ <;> first | exact yes | omega

theorem decided (known : Ordered p ρ es) (ok : decideAtom es n flag t = true) :
    t.holds p ρ ↔ flag = true := by
  rcases Bool.or_eq_true_iff.mp ok with closed | numeric
  · exact Receipts.Consequences.checked Receipts.Consequences.vacant closed
  exact contrasted (holds known numeric)

theorem polar (known : Ordered p ρ es) (ok : boolean es n flag t = true) :
    t.holds p ρ ↔ flag = true := by
  induction t generalizing flag <;> try exact decided known ok
  case not a ih =>
    have result := ih ok
    cases flag <;> simp_all
  case bin op a b ih jh =>
    cases op <;> try exact decided known ok
    all_goals cases flag <;> simp [boolean] at ok ⊢ <;> grind

#print axioms contrasted
#print axioms decided
#print axioms polar
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic
