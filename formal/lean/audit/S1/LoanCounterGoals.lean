import FlowTerms

/-! Transport scalar rule-2 proofs through a larger binder list and
interleaved aggregate hypotheses. No semantics or truth assumption for
a discarded premise is needed. The premise can be any proposition. -/
namespace Makoto.S1.Bridge.LoanGoals
set_option autoImplicit false

abbrev Slot := String × Option Carrier

structure Expanded where
  id : String
  kind : String
  binders : List Slot
  hyps : List (Option Term)
  claim : Term

def rename (f : Nat → Nat) : Term → Term
  | .var i => .var (f i)
  | .int n => .int n
  | .bool b => .bool b
  | .truth b => .truth b
  | .add a b => .add (rename f a) (rename f b)
  | .sub a b => .sub (rename f a) (rename f b)
  | .mul a b => .mul (rename f a) (rename f b)
  | .eq a b => .eq (rename f a) (rename f b)
  | .ne a b => .ne (rename f a) (rename f b)
  | .lt a b => .lt (rename f a) (rename f b)
  | .le a b => .le (rename f a) (rename f b)
  | .gt a b => .gt (rename f a) (rename f b)
  | .ge a b => .ge (rename f a) (rename f b)
  | .and a b => .and (rename f a) (rename f b)
  | .or a b => .or (rename f a) (rename f b)
  | .imp a b => .imp (rename f a) (rename f b)
  | .iff a b => .iff (rename f a) (rename f b)
  | .not a => .not (rename f a)
  | .decide a => .decide (rename f a)
  | .bnot a => .bnot (rename f a)
  | .neg a => .neg (rename f a)
  | .ite a b c => .ite (rename f a) (rename f b) (rename f c)

theorem val (f : Nat → Nat) (ρ : Env) (t : Term) :
    (rename f t).val ρ = t.val (ρ ∘ f) := by
  induction t <;> simp_all [rename,Term.val]

def typed (ds : List Slot) (ρ : Env) :=
  ∀ i name, ds[i]? = some (name,some .bool) → ρ i = 0 ∨ ρ i = 1

def slots (ds : List Slot) (f : Nat → Nat) : Nat → List (String × Carrier) → Bool
  | _, [] => true
  | i, (name,c)::bs => decide (ds[f i]? = some (name,some c)) && slots ds f (i+1) bs

theorem fits {ds : List Slot} {ρ : Env} {f : Nat → Nat} {i : Nat}
    {bs : List (String × Carrier)} (ok : slots ds f i bs = true) (good : typed ds ρ) :
    FitsAt (ρ ∘ f) i bs := by
  induction bs generalizing i with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨name,c⟩ := b
    simp only [slots,Bool.and_eq_true,decide_eq_true_eq] at ok
    cases c
    · exact ih ok.2
    · exact ⟨good _ _ ok.1, ih ok.2⟩

def index (positions : List Nat) (i : Nat) := positions[i]?.getD 0

/-- The merged Core inserts a dispatch before each return. The three
obligations following those calls have correspondingly shifted sites. -/
def relocate (name : String) : String :=
  if name = "main::count#s8.postcondition.1" then "main::count#s9.postcondition.1"
  else if name = "main::step#s0.overflow.1" then "main::step#s1.overflow.1"
  else if name = "main::step#s1.postcondition.1" then "main::step#s2.postcondition.1"
  else name

def matchesGoal (a : Goal) (b : Expanded) (positions : List Nat) : Bool :=
  let f := index positions
  decide (relocate a.id = b.id ∧ a.kind = b.kind ∧ positions.length = a.binders.length ∧ positions.Nodup) &&
  slots b.binders f 0 a.binders &&
  decide (a.hyps.map (rename f) = b.hyps.filterMap id ∧ rename f a.claim = b.claim)

def Valid (b : Expanded) :=
  ∀ ρ, typed b.binders ρ → Holds (b.hyps.filterMap id) ρ → b.claim.holds ρ

theorem transport {a : Goal} {b : Expanded} {positions : List Nat}
    (ok : matchesGoal a b positions = true) (proof : a.valid) : Valid b := by
  simp only [matchesGoal,Bool.and_eq_true,decide_eq_true_eq] at ok
  intro ρ good premises
  rw [← ok.2.1] at premises
  rw [← ok.2.2,Term.holds,val]
  apply proof _ (fits ok.1.2 good)
  intro t mem
  have h := premises _ (List.mem_map_of_mem (f := rename (index positions)) mem)
  rwa [Term.holds,val] at h

def transfers : List Goal → List (Expanded × List Nat) → Bool
  | [], [] => true
  | a::as, (b,p)::bs => matchesGoal a b p && transfers as bs
  | _, _ => false

theorem sound {as : List Goal} {bs : List (Expanded × List Nat)}
    (ok : transfers as bs = true) (proof : Bridge.Valid as) :
    ∀ item ∈ bs, Valid item.1 := by
  induction as generalizing bs with
  | nil =>
    cases bs
    · simp
    · contradiction
  | cons a as ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      obtain ⟨g,p⟩ := b
      simp only [transfers,Bool.and_eq_true] at ok
      intro item mem
      rcases List.mem_cons.mp mem with rfl|tail
      · exact transport ok.1 (proof a (List.mem_cons_self ..))
      · exact ih ok.2 (fun x hx => proof x (List.mem_cons_of_mem a hx)) item tail

#print axioms transport
#print axioms sound
end Makoto.S1.Bridge.LoanGoals
