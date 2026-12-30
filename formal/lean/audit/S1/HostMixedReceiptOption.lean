import HostMixedReceiptFacts

/-! An existentially unknown option does not expose its payload. A
    universally quantified payload guard can be narrowed to one case
    when its left operand evaluates independently of the environment. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Consequences

def payload (s : Store) (x : Nat) (t : Term) : Image → Bool
  | .node .none _ => true
  | .node .some [v] => check (put s (.bound x) v) true t
  | _ => false

def guarded (s : Store) (x : Nat) : Term → Bool
  | .bin .imp (.bin .eq a (.node _ .some (.cons (.var (.bound y)) .nil))) t =>
    decide (y = x) && (read blank a).any (payload s x t)
  | _ => false

def bindArm (s : Store) : Schema.Ty → Option Nat → Image → Option Store
  | _,none,_ => some s
  | .Option _,some x,.node .some (v::_) => some (put s (.bound x) v)
  | _,_,_ => none

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {s : Store}

theorem guardValid (known : Known s ρ) {x : Nat} {t : Term}
    (ok : guarded s x t = true) (d : Image) : t.holds p (ρ.with (.bound x) d) := by
  unfold guarded at ok
  split at ok
  · simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at ok
    obtain ⟨rfl,v,h,pass⟩ := ok
    simp only [Term.holdsImp,Term.holdsEq,evaluated vacant h,Term.valNode,Term.valCons,
      Term.valNil,Image.childrenNode,Term.valVar,Valuation.with,if_true]
    intro eq
    subst v
    exact (checked (updated known _ _) pass).mpr rfl
  contradiction

omit [Meaning] in
theorem boundArm (known : Known s ρ) {ty : Schema.Ty} {x : Option Nat} {v : Image} {s' : Store}
    (ok : bindArm s ty x v = some s') : Known s' (ρ.opened p ty x v) := by
  unfold bindArm at ok
  split at ok
  · cases ok
    exact known
  · cases ok
    exact updated known _ _
  contradiction

def close (s : Store) : Term → Bool
  | .bin .and a b => close s a && close s b
  | .all x ty a => interval s x ty (splitGuard a) || guarded s x a || check blank true a
  | .pick ty k x t a b =>
    (read s t).any fun d =>
      if k.all (tagged ty d == ·) then (bindArm s ty x d).any (fun u => close u a)
      else close s b
  | t => check s true t

theorem closed (known : Known s ρ) {t : Term} (ok : close s t = true) : t.holds p ρ := by
  induction t generalizing s ρ <;> try exact (checked known (w := true) ok).mpr rfl
  case bin op a b ih jh =>
    cases op <;> try exact (checked known (w := true) ok).mpr rfl
    obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp ok
    exact ⟨ih known u,jh known v⟩
  case all x ty a _ =>
    simp only [close,Bool.or_eq_true] at ok
    rcases ok with (l | g) | r
    · exact universal known l
    · exact fun d _ => guardValid known g d
    exact fun _ _ => (checked vacant r).mpr rfl
  case pick ty k x t a b _ ih jh =>
    simp only [close,Option.any_eq_true] at ok
    obtain ⟨v,h,choice⟩ := ok
    rw [Term.holdsPick,evaluated known h]
    split at choice
    · rename_i take
      rw [if_pos take]
      simp only [Option.any_eq_true] at choice
      obtain ⟨u,bind,ok⟩ := choice
      exact ih (boundArm known bind) ok
    rename_i skip
    rw [if_neg skip]
    exact jh known choice

def directly (g : Obligation) : Bool :=
  let s := g.hyps.foldl extend blank
  decide (g.claim ∈ g.hyps) || close s g.claim || compareValues s g.hyps g.claim

theorem directlyValid {g : Obligation} (yes : directly g = true) : g.Valid p := by
  intro r _ hyps
  simp only [directly,Bool.or_eq_true,decide_eq_true_eq] at yes
  rcases yes with (mem | h) | h
  · exact hyps _ mem
  · exact closed (collected g.hyps vacant hyps) h
  exact comparedValues (collected g.hyps vacant hyps) hyps h

/-- Learn only from the positive pieces of conjunctive hypotheses.
    Try the intact hypotheses first so an exact whole match stays usable. -/
def prove (g : Obligation) : Bool :=
  directly g || directly (Intervals.split g)

theorem valid {g : Obligation} (yes : prove g = true) : g.Valid p := by
  rcases (Bool.or_eq_true _ _).mp yes with intact | pieces
  · exact directlyValid intact
  exact Intervals.combined (directlyValid pieces)

end Receipts.Consequences

#print axioms Receipts.Consequences.guardValid
#print axioms Receipts.Consequences.boundArm
#print axioms Receipts.Consequences.closed
#print axioms Receipts.Consequences.directlyValid
#print axioms Receipts.Consequences.valid
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
