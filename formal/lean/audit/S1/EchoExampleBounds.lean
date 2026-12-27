import EchoExampleValues
import EchoRowFacts

/-! Check a quantified clause over the actual length of its sequence.
    Both guarded spellings use the same integer interval, even for the
    empty array. A missing answer never counts as a false assertion. -/
namespace Makoto.S1.Raw.Full.Goal.ExampleGoals.Closed
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def allBefore (p : Program) (i : Nat) (t : Term) : Nat → Option Bool
  | 0 => some true
  | n+1 => do return (← allBefore p i t n) && (← test p (assign i n) t)

variable {p : Program} {ρ : Valuation} {a b t : Term} {i n : Nat} {r : Bool}

theorem exactAllBefore [Meaning] (ok : allBefore p i t n = some r) :
    (∀ j : Int, 0 ≤ j → j < n → t.holds p (ρ.with (.bound i) (.int j))) ↔ r = true := by
  induction n generalizing r with
  | zero => cases ok; exact ⟨fun _ => rfl,fun _ _ lo hi => by omega⟩
  | succ n ih =>
    simp only [allBefore,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨x,h,y,k,rfl⟩ := ok
    rw [Bool.and_eq_true,← ih h,← exactTest (knowsBound ρ i n) k]
    exact ⟨fun all => ⟨fun j lo hi => all j lo (by omega),all n (by omega) (by omega)⟩,
      fun ⟨left,right⟩ j lo hi => by
        by_cases h : j < n
        · exact left j lo h
        · rw [show j = n by omega]; exact right⟩

def below (i : Nat) (xs body : Term) (single : Bool) : Term :=
  let x := Term.var (.bound i)
  let lower := (Term.int 0).le x
  let upper := x.lt xs.len
  .all i .MathInt (if single then (lower.and upper).imp body else lower.imp (upper.imp body))

def bounded (p : Program) (i : Nat) (xs body : Term) : Option Bool := do
  let v ← value p empty xs
  allBefore p i body v.children.length

theorem exactBounded [Meaning] {xs body : Term} (single : Bool)
    (ok : bounded p i xs body = some r) : (below i xs body single).holds p ρ ↔ r = true := by
  obtain ⟨v,left,rest⟩ := (Option.bind_eq_some_iff ..).mp ok
  rw [← exactAllBefore (ρ := ρ) rest]
  cases single <;> simp only [below,Bool.false_eq_true,if_false,if_true,Term.imp,Term.and,
    Term.le,Term.lt,EchoRows.holdsAllMath,Term.holdsImp,Term.holdsAnd,Term.holdsLe,Term.holdsLt,
    Term.valInt,Term.valVar,EchoRows.withBound,Image.numInt,Term.valLen,
    exactValue (knowsEmpty _) left,and_imp]

def finite (p : Program) (i : Nat) (t : Term) : Option Bool :=
  match t with
  | .bin .imp _ (.bin .imp (.bin .lt _ (.len xs)) body) =>
    if Term.all i .MathInt t = below i xs body false then bounded p i xs body else none
  | .bin .imp (.bin .and _ (.bin .lt _ (.len xs))) body =>
    if Term.all i .MathInt t = below i xs body true then bounded p i xs body else none
  | _ => none

theorem exactFinite [Meaning] (ok : finite p i t = some r) :
    (Term.all i .MathInt t).holds p ρ ↔ r = true := by
  unfold finite at ok
  split at ok <;> try contradiction
  all_goals
    split at ok <;> try contradiction
    rename_i eq
    rw [eq]
    exact exactBounded _ ok

def someWord (n : Term) : Term := .node (.Option (.Int .U16)) .some (.cons n .nil)

def payload (i : Nat) (n : Int) : Term :=
  let x := Term.var (.bound i)
  .all i (.Int .U16) (((someWord (.int n)).eq (someWord x)).imp (x.range .U16))

def payloadOk (i : Nat) (t : Term) : Option Bool :=
  match t with
  | .bin .imp (.bin .eq (.node _ _ (.cons (.int n) _)) _) _ =>
    if Term.all i (.Int .U16) t = payload i n then some (Data.inRange .U16 n) else none
  | _ => none

theorem exactPayload [Meaning] (ok : payloadOk i t = some r) :
    (Term.all i (.Int .U16) t).holds p ρ ↔ r = true := by
  unfold payloadOk at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i eq
  rw [eq]
  cases ok
  simp [payload,someWord,Term.range,between]

def decideTerm (p : Program) : Term → Option Bool
  | .bin .and a b => do return (← decideTerm p a) && (← decideTerm p b)
  | .not t => do return !(← decideTerm p t)
  | .all i .MathInt a => finite p i a
  | .all i (.Int .U16) a => payloadOk i a
  | t => test p empty t

theorem exactDecision [Meaning] (ok : decideTerm p t = some r) : t.holds p ρ ↔ r = true := by
  induction t using decideTerm.induct generalizing r with
  | case1 a b ih jh =>
    simp only [decideTerm,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,left,_,right,rfl⟩ := ok
    simp [ih left,jh right]
  | case2 t ih =>
    simp only [decideTerm,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,h,rfl⟩ := ok
    simp [ih h]
  | case3 => exact exactFinite ok
  | case4 => exact exactPayload ok
  | case5 => rw [decideTerm] at ok <;> first | exact exactTest (knowsEmpty ρ) ok | assumption

#print axioms exactDecision
end Makoto.S1.Raw.Full.Goal.ExampleGoals.Closed
