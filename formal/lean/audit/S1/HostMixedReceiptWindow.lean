import HostMixedReceiptLogic

/-! A bounded universal is accepted only with its actual lower and upper
    guards on the quantified integer. Compute both endpoints without any
    variable assignments. Enumerate the entire interval or fail closed. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Consequences

def splitGuard : Term → Term
  | .bin .imp (.bin .and a b) c => .bin .imp a (.bin .imp b c)
  | t => t

def integer : Schema.Ty → Bool
  | .Int _ | .MathInt => true
  | _ => false

def visit (s : Store) (x : Nat) (body : Term) (lo hi : Image) : Bool :=
  let width := (hi.num - lo.num).toNat
  decide (width ≤ 64) &&
    (List.range width).all fun k => check (put s (.bound x) (.int (lo.num + k))) true body

def interval (s : Store) (x : Nat) (ty : Schema.Ty) : Term → Bool
  | .bin .imp (.bin .le lo (.var (.bound a)))
      (.bin .imp (.bin .lt (.var (.bound b)) hi) body) =>
      integer ty && decide (a = x ∧ b = x) &&
        (read blank lo).any fun l => (read blank hi).any fun h => visit s x body l h
  | _ => false

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {s : Store}

theorem splitHolds (t : Term) : (splitGuard t).holds p ρ ↔ t.holds p ρ := by
  unfold splitGuard
  split
  · simp [and_imp]
  rfl

omit [Meaning] in
theorem isNumber {d : Image} {ty : Schema.Ty} (fit : Fit p false ty d) (yes : integer ty = true) :
    ∃ n, d = .int n := by
  cases fit <;> try contradiction
  all_goals exact ⟨_,rfl⟩

theorem visited (known : Known s ρ) {x : Nat} {body : Term} {lo hi : Image}
    (ok : visit s x body lo hi = true) (n : Int) (left : lo.num ≤ n) (right : n < hi.num) :
    body.holds p (ρ.with (.bound x) (.int n)) := by
  have mem : (n - lo.num).toNat ∈ List.range (hi.num - lo.num).toNat := by
    rw [List.mem_range]
    omega
  have pass := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp ok).2 _ mem
  have eq : lo.num + ((n - lo.num).toNat : Int) = n := by omega
  rw [eq] at pass
  exact (checked (updated known _ _) pass).mpr rfl

theorem covered (known : Known s ρ) {x : Nat} {ty : Schema.Ty} {t : Term}
    (ok : interval s x ty t = true) {d : Image} (fit : Fit p false ty d) :
    t.holds p (ρ.with (.bound x) d) := by
  unfold interval at ok
  split at ok
  · simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at ok
    obtain ⟨⟨yes,rfl,rfl⟩,lo,l,hi,h,pass⟩ := ok
    obtain ⟨n,rfl⟩ := isNumber fit yes
    simp only [Term.holdsImp,Term.holdsLe,Term.holdsLt,Term.valVar,
      evaluated vacant l,evaluated vacant h,Valuation.with,if_true,Image.numInt]
    exact visited known pass n
  contradiction

theorem universal (known : Known s ρ) {x : Nat} {ty : Schema.Ty} {t : Term}
    (ok : interval s x ty (splitGuard t) = true) :
    (Term.all x ty t).holds p ρ := by
  intro d fit
  exact (splitHolds t).mp (covered known ok fit)

end Receipts.Consequences

#print axioms Receipts.Consequences.splitHolds
#print axioms Receipts.Consequences.isNumber
#print axioms Receipts.Consequences.visited
#print axioms Receipts.Consequences.covered
#print axioms Receipts.Consequences.universal
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
