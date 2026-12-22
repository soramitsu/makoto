import SailFields

/-! Scattered Arm instruction dispatch up to the handler call or throw.
The two interpretations differ in their slice, nested-match and bit update
operations. The concrete rows come from separate source and C readers. -/
namespace NiuePay.Dispatch
open SailFields (Field slice extract argument)
set_option autoImplicit false

abbrev Test := Nat × Nat × Nat

structure Row where
  tag : Nat
  need : List Test
  avoid : List Test
  nested : Bool
  invalid : List (Nat × Nat)
  target : String
  fields : List Field
  loc : String
  deriving DecidableEq

inductive Exit where
  | call (handler : String) (args : List Nat)
  | constrained (loc : String)
  | undefined (loc : String)
  deriving DecidableEq

abbrev Outcome := Int × Exit

/-- A (0,0) comparison checks the entire input word. The C operand order
for a proper subfield is (mask shift, opcode shift). -/
def change (f : Field) : Field := if f = (0,0) then f else (f.2,64-f.1)

def valid (n : Nat) (f : Field) :=
  decide (32 ≤ f.1 ∧ f.1 < 64 ∧ f.2 + (64-f.1) ≤ n)

def field (c : Bool) (w : Nat) (f : Field) :=
  if f = (0,0) then w else if c then extract w f else slice w f

def fixTest (t : Test) : Test :=
  let f := change (t.1,t.2.1)
  (f.1,f.2,t.2.2)

def testOK (n : Nat) (t : Test) :=
  decide ((t.1,t.2.1) = (0,0)) || valid n (t.1,t.2.1)

def hits (c : Bool) (w : Nat) (t : Test) :=
  field c w (t.1,t.2.1) == t.2.2

theorem hit_change {n : Nat} (w : Nat) (t : Test) (ok : testOK n t = true) :
    hits false w (fixTest t) = hits true w t := by
  obtain ⟨a,b,v⟩ := t
  by_cases h : (a,b) = (0,0)
  · simp [fixTest, change, h, hits, field]
  have hv : valid n (a,b) = true := by simpa [testOK,h] using ok
  obtain ⟨_,ha,_⟩ := of_decide_eq_true hv
  change a < 64 at ha
  have h' : (b,64-a) ≠ (0,0) := by simp; omega
  unfold hits fixTest
  simp only [change, h, if_false, field, h', Bool.false_eq_true, if_true, argument w (a,b) ha]

theorem all_change {n : Nat} (w : Nat) (ts : List Test) (ok : ts.all (testOK n) = true) :
    (ts.map fixTest).all (hits false w) = ts.all (hits true w) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.all_cons] at ok
    obtain ⟨head,rest⟩ := Bool.and_eq_true_iff.mp ok
    simp only [List.map_cons,List.all_cons,hit_change w t head,ih rest]

theorem any_change {n : Nat} (w : Nat) (ts : List Test) (ok : ts.all (testOK n) = true) :
    (ts.map fixTest).any (hits false w) = ts.any (hits true w) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.all_cons,Bool.and_eq_true_iff] at ok
    simp only [List.map_cons,List.any_cons,hit_change w t ok.1,ih ok.2]

/-- The generated constructor uses update_fbits(0, 0, b). The clear arm
returns zero, the set arm is 0 OR (b << 0). -/
def putBit (b : Nat) := if (b &&& 1) = 1 then 0 ||| (b <<< 0) else 0

def bad (c : Bool) (w : Nat) (p : Nat × Nat) :=
  (if c then putBit (1 &&& (w >>> p.1)) else slice w (p.1,1)) != p.2

theorem bad_eq (w : Nat) : bad true w = bad false w := by
  funext p
  have m (x : Nat) : 1 &&& x = x % 2 := by
    rw [Nat.and_comm]
    exact Nat.and_two_pow_sub_one_eq_mod x 1
  have small : ∀ x : Nat, x < 2 → putBit x = x := by
    intro x hx
    rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl <;> decide
  simp only [bad, m, small _ (Nat.mod_lt _ (by decide : 0 < 2)), slice, Nat.shiftRight_eq_div_pow]
  rfl

def lowMatch (c : Bool) (w : Nat) : Bool :=
  if c then extract (extract w (59,0)) (62,3) == 3
  else slice (slice w (0,5)) (3,2) == 3

theorem low_eq (w : Nat) : lowMatch true w = lowMatch false w := by
  unfold lowMatch
  rw [argument w (59,0) (by decide),argument _ (62,3) (by decide)]
  rfl

def eligible (c : Bool) (w : Nat) (see : Int) (r : Row) :=
  r.need.all (hits c w) && !(r.avoid.any (hits c w)) &&
    !(r.nested && lowMatch c w) && decide (see < (r.tag : Int))

def choose (c : Bool) (w : Nat) (see : Int) (rs : List Row) : Option Outcome :=
  (rs.find? (eligible c w see)).map fun r =>
    ((r.tag : Int), if r.invalid.any (bad c w) then .constrained r.loc
      else .call r.target (r.fields.map (if c then extract w else slice w)))

def dispatch (c : Bool) (rs : List Row) (miss : String) (w : Nat) (see : Int) : Outcome :=
  (choose c w see rs).getD (see, .undefined miss)

def norm (r : Row) : Row :=
  {r with need := r.need.map fixTest, avoid := r.avoid.map fixTest,
          fields := r.fields.map fun f => (f.2,64-f.1)}

def safe (n : Nat) (r : Row) :=
  r.need.all (testOK n) && r.avoid.all (testOK n) &&
  r.fields.all (valid n) && r.invalid.all (fun p => decide (p.1 < n ∧ p.2 < 2))

def agree (n : Nat) (s c : List Row) := c.all (safe n) && decide (c.map norm = s)

def Same (s c : List Row) := ∀ (w : Nat) (see : Int), choose true w see c = choose false w see s

theorem translated {s c : List Row} {n : Nat} (ok : agree n s c = true) : Same s c := by
  obtain ⟨hv,he⟩ := Bool.and_eq_true_iff.mp ok
  rw [← of_decide_eq_true he]
  clear he ok
  intro w see
  induction c with
  | nil => rfl
  | cons a cs ih =>
    simp only [List.all_cons,Bool.and_eq_true_iff,safe] at hv
    have guard : eligible false w see (norm a) = eligible true w see a := by
      simp only [eligible,norm,all_change w _ hv.1.1.1.1,any_change w _ hv.1.1.1.2,low_eq]
      rfl
    have args : a.fields.map (extract w) = (norm a).fields.map (slice w) := by
      simp only [norm,List.map_map]
      apply List.map_congr_left
      intro f hf
      exact argument w f (of_decide_eq_true (List.all_eq_true.mp hv.1.1.2 f hf)).2.1
    simp only [choose,List.map_cons,List.find?_cons,guard]
    cases e : eligible true w see a
    · exact ih hv.2
    · simp only [Option.map_some,Bool.false_eq_true,if_false,if_true,bad_eq,args]
      rfl

theorem append {s c s' c' : List Row} (h : Same s c) (h' : Same s' c') :
    Same (s ++ s') (c ++ c') := by
  intro w see
  have go (b : Bool) (l r : List Row) :
      choose b w see (l ++ r) = (choose b w see l).or (choose b w see r) := by
    unfold choose
    rw [List.find?_append]
    cases l.find? (eligible b w see) <;> rfl
  rw [go,go,h w see,h' w see]

abbrev Arm := List Test × String

def route (c : Bool) (arms : List Arm) (w : Nat) : Option String :=
  (arms.find? (fun a => a.1.all (hits c w))).map Prod.snd

def convert (arms : List Arm) := arms.map fun a => (a.1.map fixTest, a.2)

theorem route_eq (arms : List Arm) (w : Nat)
    (ok : arms.all (fun a => a.1.all (testOK 32)) = true) :
    route true arms w = route false (convert arms) w := by
  induction arms with
  | nil => rfl
  | cons a as ih =>
    simp only [List.all_cons,Bool.and_eq_true_iff] at ok
    simp only [route,convert,List.map_cons,List.find?_cons,all_change w _ ok.1]
    split
    · rfl
    · exact ih ok.2

/-- Any matching stateful call and throw implementations can consume the
same event, including the signed SEE value at that boundary. -/
theorem resume {s c : List Row} (h : Same s c) (miss : String) (w : Nat) (see : Int)
    {α β : Type} (left : Outcome → α) (right : Outcome → β) (rel : α → β → Prop)
    (callbacks : ∀ o, rel (left o) (right o)) :
    rel (left (dispatch true c miss w see)) (right (dispatch false s miss w see)) := by
  unfold dispatch
  rw [h w see]
  exact callbacks _

#print axioms translated
#print axioms append
#print axioms route_eq
#print axioms resume
end NiuePay.Dispatch
