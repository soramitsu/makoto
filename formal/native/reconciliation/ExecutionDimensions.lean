import ExecutionOperands

/-! SME decoder calls at the repaired compiler's 195 dimension sites.
The decoder reads the current length, then a feature test. Both helpers
must return normally. The projection ends on entry to the selected
execution routine, a failed feature test, or the wildcard unit return. -/
namespace NiuePay.ExecutionDimensions
open ExecutionOperands
set_option autoImplicit false

def lengths : List Int := [128,256,512,1024,2048]
def sizes : List Int := [16,32,64]

def formula (n e : Int) : Int := (n / e) * (n / e) * e

def index (n e : Int) : Int := n / e * (n / e * e)

def divide (a b : Int) : Option Int := do
  let x ← getSigned a
  let y ← getSigned b
  if y > 0 then getSigned (x / y) else none

def multiply (a b : Int) : Option Int := do
  let x ← getSigned a
  let y ← getSigned b
  getSigned (x * y)

/-- Each conversion to a machine integer is checked at the point of use.
    For a positive divisor GMP uses floor division. -/
def computed (n e : Int) : Option Int := do
  let a ← divide n e
  let b ← divide n e
  let c ← multiply a b
  multiply c e

theorem arithmetic (n e : Int) (len : n ∈ lengths) (size : e ∈ sizes) :
    e > 0 ∧ n % e = 0 ∧ fits n ∧ fits (formula n e) ∧
    formula n e = index n e ∧ computed n e = some (formula n e) := by
  simp only [lengths, sizes, List.mem_cons, List.not_mem_nil, or_false] at len size
  rcases len with rfl | rfl | rfl | rfl | rfl <;>
    rcases size with rfl | rfl | rfl <;> decide

structure Arm where
  length : Int
  folded : Option Int

def Arm.valid (e : Int) (a : Arm) : Bool :=
  decide (a.length ∈ lengths) &&
    match a.folded with
    | none => true
    | some literal => literal == formula a.length e

def Arm.output (e : Int) (a : Arm) : Option Int :=
  match a.folded with
  | none => computed a.length e
  | some literal => getSigned literal

theorem output_eq (e : Int) (size : e ∈ sizes) (a : Arm) (valid : a.valid e) :
    getSigned a.length = some a.length ∧ a.output e = some (formula a.length e) ∧
    formula a.length e = index a.length e := by
  simp only [Arm.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨len,h⟩ := valid
  obtain ⟨_,_,fit,result,assoc,c⟩ := arithmetic _ _ len size
  refine ⟨if_pos fit, ?_, assoc⟩
  cases split : a.folded with
  | none => simpa only [Arm.output,split] using c
  | some k =>
    simp only [split,beq_iff_eq] at h
    subst k
    simp only [Arm.output,split,getSigned,if_pos result]

structure Decoder where
  name : String
  current : String
  feature : String
  executor : String
  size : Int
  arms : List Arm
  rest : List Slot

def Decoder.valid (d : Decoder) : Bool :=
  decide (d.size ∈ sizes) && d.arms.all (Arm.valid d.size) && noOther d.rest &&
    d.arms.map Arm.length == lengths

abbrev Args := List (Argument Unit)

inductive Result where
  | undefinedInstruction
  | returned
  | call (name : String) (values : Args)

def sourceArgs (d : Decoder) (a : Arm) (word : Nat) : Args :=
  .number a.length :: .number (formula a.length d.size) ::
    sailCall word (fun _ => ()) 2 d.rest

def cArgs (d : Decoder) (a : Arm) (word : Nat) : Option Args := do
  let n ← getSigned a.length
  let x ← a.output d.size
  let xs ← cCall word (fun _ => ()) 2 d.rest
  return .number n :: .number x :: xs

theorem all_arguments (d : Decoder) (ok : d.valid) (a : Arm) (mem : a ∈ d.arms)
    (word : Nat) : cArgs d a word = some (sourceArgs d a word) ∧
    formula a.length d.size = index a.length d.size := by
  simp only [Decoder.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨sz,arms⟩,tail⟩,_⟩ := ok
  obtain ⟨n,x,eq⟩ := output_eq _ sz a (List.all_eq_true.mp arms a mem)
  refine ⟨?_,eq⟩
  rw [cArgs,n,x,closed _ _ _ _ _ ((noOther_iff _).mp tail)]
  rfl

def sourceSelect (d : Decoder) (word : Nat) (n : Int) : List Arm → Result
  | [] => .returned
  | a :: as => if n = a.length then .call d.executor (sourceArgs d a word)
               else sourceSelect d word n as

def cSelect (d : Decoder) (word : Nat) (n : Int) : List Arm → Option Result
  | [] => some .returned
  | a :: as => if !(n == a.length) then cSelect d word n as
               else Result.call d.executor <$> cArgs d a word

theorem select_eq (d : Decoder) (ok : d.valid) (word : Nat) (n : Int)
    (xs : List Arm) (incl : xs ⊆ d.arms) :
    cSelect d word n xs = some (sourceSelect d word n xs) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have arg := (all_arguments d ok a (incl (by simp)) word).1
    have sub : as ⊆ d.arms := fun _ h => incl (List.mem_cons_of_mem _ h)
    by_cases e : n = a.length <;> simp [sourceSelect,cSelect,e,arg,ih sub]

def sail (d : Decoder) (word : Nat) (current : String → Int) (feature : String → Bool) :=
  if feature d.feature then sourceSelect d word (current d.current) d.arms
  else Result.undefinedInstruction

def emitted (d : Decoder) (word : Nat) (current : String → Int) (feature : String → Bool) :=
  if !(feature d.feature) then some Result.undefinedInstruction
  else cSelect d word (current d.current) d.arms

theorem guarded (d : Decoder) (ok : d.valid) (word : Nat)
    (current : String → Int) (feature : String → Bool) :
    emitted d word current feature = some (sail d word current feature) := by
  have reach := select_eq d ok word (current d.current) d.arms (by exact fun _ h => h)
  cases h : feature d.feature <;> simp [sail,emitted,h,reach]

structure Replies (σ : Type) where
  current : String → σ → σ × Int
  enabled : String → σ → σ × Bool

/-- The length helper always runs first. Both replies may update the state. -/
def run {σ : Type} (o : Replies σ) (c : Bool) (d : Decoder) (word : Nat) (s : σ) :=
  let (t,n) := o.current d.current s
  let (u,b) := o.enabled d.feature t
  (u, if c then emitted d word (fun _ => n) (fun _ => b)
      else some (sail d word (fun _ => n) (fun _ => b)))

theorem related {σ τ : Type} (l : Replies σ) (r : Replies τ) (R : σ → τ → Prop)
    (d : Decoder) (ok : d.valid) (word : Nat)
    (len : ∀ s t, R s t →
      R (l.current d.current s).1 (r.current d.current t).1 ∧
      (l.current d.current s).2 = (r.current d.current t).2)
    (feat : ∀ s t, R s t →
      R (l.enabled d.feature s).1 (r.enabled d.feature t).1 ∧
      (l.enabled d.feature s).2 = (r.enabled d.feature t).2)
    (s : σ) (t : τ) (h : R s t) :
    R (run l false d word s).1 (run r true d word t).1 ∧
    (run l false d word s).2 = (run r true d word t).2 := by
  obtain ⟨p,n⟩ := len s t h
  obtain ⟨q,b⟩ := feat _ _ p
  refine ⟨q,?_⟩
  simp only [run,Bool.false_eq_true,↓reduceIte,n,b,guarded d ok]

theorem negative_cases :
    divide 128 0 = none ∧ multiply (2^62) 2 = none ∧
    computed 128 32 ≠ some 256 ∧
    Arm.valid 32 ⟨128,some 513⟩ = false ∧ Arm.valid 32 ⟨255,none⟩ = false := by
  decide

#print axioms arithmetic
#print axioms output_eq
#print axioms all_arguments
#print axioms select_eq
#print axioms guarded
#print axioms related
#print axioms negative_cases
end NiuePay.ExecutionDimensions
