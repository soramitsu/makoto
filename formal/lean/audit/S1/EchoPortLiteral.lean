import EchoRowFacts

/-! A checked result for parse_port on a literal of any length.
    Compare all byte positions with the released decimal recurrence and
    valid_port predicate, including empty and out-of-range cases. -/
namespace Makoto.S1.Raw.Full.Goal.EchoPortLiteral
open Schema EchoRows MakotoPkg.m_echo
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def between (xs : List Int) (lo hi : Int) : Bool :=
  (List.range xs.length).all fun i =>
    decide (lo ≤ Makoto.Seq.get xs i ∧ Makoto.Seq.get xs i ≤ hi)

theorem betweenIff (xs : List Int) (lo hi : Int) :
    between xs lo hi = true ↔ ∀ i : Int, 0 ≤ i ∧ i < Makoto.Seq.len xs →
      lo ≤ Makoto.Seq.get xs i ∧ Makoto.Seq.get xs i ≤ hi := by
  simp only [between,List.all_eq_true,List.mem_range,decide_eq_true_eq,Makoto.Seq.len]
  constructor
  · intro h i bounds
    simpa only [Int.toNat_of_nonneg bounds.1] using h i.toNat (by omega)
  · intro h i hi
    exact h i (by omega)

theorem bytes {xs : List Int} (ok : between xs 0 255 = true) : EchoParse.Bytes xs :=
  fun i lo hi => (betweenIff xs 0 255).mp ok i ⟨lo,hi⟩

def decimal (xs : List Int) : Nat → Int
  | 0 => 0
  | n+1 => decimal xs n * 10 + (Makoto.Seq.get xs n - 48)

theorem exactDecimal {xs : List Int} (valid : EchoParse.Bytes xs) {n : Nat}
    (enough : n ≤ xs.length) : decimal xs n = sf_decimal xs n := by
  unfold EchoParse.Bytes at valid
  induction n with
  | zero =>
    rw [sf_decimal,dif_pos valid]
    simp [decimal]
  | succ n ih =>
    have bound : (↑(n+1 : Nat) : Int) ≤ Makoto.Seq.len xs := by
      unfold Makoto.Seq.len; omega
    have positive : ¬(↑(n+1 : Nat) : Int) ≤ 0 := by omega
    rw [sf_decimal,dif_pos valid]
    simp only [dif_neg positive,dif_neg (show ¬(↑(n+1 : Nat) : Int) > Makoto.Seq.len xs by omega),decimal,
      show (↑(n+1 : Nat) : Int) - 1 = n by omega,ih (by omega)]

def validPort (xs : List Int) : Bool :=
  decide (1 ≤ xs.length ∧ xs.length ≤ 5) && between xs 48 57 &&
    decide (1 ≤ decimal xs xs.length ∧ decimal xs xs.length ≤ 65535)

def answer (xs : List Int) : Option Int :=
  if validPort xs then some (decimal xs xs.length) else none

theorem validIff {xs : List Int} (valid : EchoParse.Bytes xs) :
    validPort xs = true ↔ sf_valid_port xs := by
  have length : (1 ≤ xs.length ∧ xs.length ≤ 5) ↔
      1 ≤ Makoto.Seq.len xs ∧ Makoto.Seq.len xs ≤ 5 := by
    unfold Makoto.Seq.len; omega
  simp only [validPort,sf_valid_port,Bool.and_eq_true,decide_eq_true_eq,
    length,betweenIff,exactDecimal valid (Nat.le_refl xs.length),and_assoc,Makoto.Seq.len]

theorem unique {xs : List Int} (valid : EchoParse.Bytes xs) {o : Option Int}
    (result : WindowsValues.returned xs o) : o = answer xs := by
  cases o with
  | none =>
    change ¬sf_valid_port xs at result
    exact (if_neg (mt (validIff valid).mp result)).symm
  | some n =>
    change sf_valid_port xs ∧ n = sf_decimal xs (Makoto.Seq.len xs) at result
    rw [answer,if_pos ((validIff valid).mpr result.1),result.2,exactDecimal valid (Nat.le_refl _)]
    rfl

def resultTy : Schema.Ty := .Option (.Int .U16)
def variableAt (i : Nat) : Term := .var (.free i resultTy)

def elements : List Int → Term
  | [] => .nil
  | x::xs => .cons (.int x) (elements xs)

def literal (xs : List Int) : Term := .node (.Array (.Int .U8) xs.length) .list (elements xs)

def output : Option Int → Term
  | none => .node resultTy .none .nil
  | some n => .node resultTy .some (.cons (.int n) .nil)

def clause (i : Nat) (xs : List Int) : Term :=
  let x := literal xs
  let valid := Term.app 1 (.cons x .nil)
  let val := Term.app 0 (.cons x (.cons (.len x) .nil))
  .pick resultTy (some 1) (some 1) (variableAt i)
    (.bin .and valid (.bin .eq (.var (.bound 1)) val))
    (.pick resultTy (some 0) none (variableAt i) (.not valid) (.prop false))

variable {p : Program} [m : Meaning] {ρ : Valuation} {i : Nat} {xs : List Int}

@[simp] theorem literalVal (p : Program) (ρ : Valuation) (xs : List Int) :
    (literal xs).val p ρ = imageList xs := by
  suffices h : ((elements xs).val p ρ).children = xs.map Image.int by
    simp [literal,h,imageList]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [elements,ih]

@[simp] theorem outputVal (p : Program) (ρ : Valuation) (o : Option Int) :
    (output o).val p ρ = imageOption o := by cases o <;> rfl

theorem forced (model : EchoModel.Exact m) (valid : EchoParse.Bytes xs)
    (typed : Fit p false resultTy (ρ (.free i resultTy))) (h : (clause i xs).holds p ρ) :
    ρ (.free i resultTy) = imageOption (answer xs) := by
  obtain ⟨o,result⟩ := fitOption typed
  unfold resultTy at result
  have dec : ∀ k : Int, Meaning.value 0 [imageList xs,.int k] = .int (sf_decimal xs k) :=
    (model xs valid).1
  have port : Meaning.truth 1 [imageList xs] ↔ sf_valid_port xs := (model xs valid).2
  have eq : (clause i xs).holds p ρ ↔ WindowsValues.returned xs o := by
    cases o <;> simp [clause,variableAt,resultTy,Term.holdsPick,result,tagged,Valuation.opened,
      inside,chosen,Term.holdsApp,Term.valApp,port,dec,WindowsValues.returned,
      imageOption,-optionNone,-optionSome]
  rw [← unique valid (eq.mp h)]
  exact result

#print axioms forced
end Makoto.S1.Raw.Full.Goal.EchoPortLiteral
