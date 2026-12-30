import DataArithmeticMethod

/-! Follow bounded chains of value equalities. Reading a stored
    value requires equal indices and a proof the write was in bounds. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Splicing
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def writeValue (es : Edges) (n : Nat) : Term → Term
  | .get ty (.set q src i v) j =>
    if path es n (.int 0) i 0 && path es n i (.len src) (-1) &&
        path es n i j 0 && path es n j i 0
    then v else .get ty (.set q src i v) j
  | a => a

def chase (hs : List Term) (es : Edges) (n : Nat) : Nat → Term → Term
  | 0,a => a
  | k+1,.var x =>
    let t := Receipts.Limits.lookupValue (.var x) hs
    if t == .var x then t else chase hs es n k t
  | k+1,.get ty a i =>
    writeValue es n (.get ty (chase hs es n k a) (chase hs es n k i))
  | k+1,.bin op a b => .bin op (chase hs es n k a) (chase hs es n k b)
  | _+1,a => a

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {es : Edges} {n : Nat}
    {hs : List Term}

theorem writeValueSame (edges : Ordered p ρ es) (t : Term) :
    (writeValue es n t).val p ρ = t.val p ρ := by
  unfold writeValue
  split <;> try rfl
  rename_i ty q src i v j
  split <;> try rfl
  rename_i ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := ok
  have low := along edges a
  have high := along edges b
  have ij := along edges c
  have ji := along edges d
  simp only [Term.valInt,Term.valLen,Image.numInt] at low high
  have equal : (j.val p ρ).num = (i.val p ρ).num := by omega
  have good : (i.val p ρ).num.toNat < (src.val p ρ).children.length := by omega
  have pos : 0 ≤ (i.val p ρ).num := by omega
  simp [equal,Goal.replace,nth,pos,good]

theorem chased (known : Receipts.Agreement.TrueAt p ρ hs) (edges : Ordered p ρ es)
    (k : Nat) (t : Term) : (chase hs es n k t).val p ρ = t.val p ρ := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    cases t <;> try rfl
    case var x =>
      rw [chase]
      split
      · exact Receipts.Limits.found known _
      rw [ih,Receipts.Limits.found known]
    case get => rw [chase,writeValueSame edges]; simp only [Term.valGet,ih]
    case bin => simp only [chase,Term.valBin,ih]

#print axioms writeValueSame
#print axioms chased
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Splicing
