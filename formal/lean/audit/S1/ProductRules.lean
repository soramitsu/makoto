import ProductEquations
import DataCertBounds

/-! A replay fragment for the two loop invariants of the product example.
    The rule is a hint. All operand identities, equalities and guard facts
    must be present in the question. The result is uniform in the assignment. -/
namespace Makoto.S1.Raw.Full.Goal.Cert.Product
open NativeProof
open NativeProof.RawGround (Raw)
open NativeProof.EvidenceReplay (Matrix)
set_option autoImplicit false
set_option maxHeartbeats 5000000

inductive Rule where
  | entry (i m s j : Nat)
  | post (i m s n flag : Nat)
  | outer (i m s j flag a b : Nat)
  | inner (i m s j a b c d : Nat)

def mul (i m : Nat) : Raw := .infixOp .mul (.var i) (.var m)
def sum (i m j : Nat) : Raw := .infixOp .add (mul i m) (.var j)
def succTerm (i : Nat) : Raw := .infixOp .add (.var i) (.int 1)
def eq (i : Nat) (t : Raw) : Raw := .infixOp .eq (.var i) t
def le (i n : Nat) : Raw := .infixOp .le (.var i) (.var n)
def test (i n : Nat) : Raw := .app (.const "decide") [.infixOp .lt (.var i) (.var n)]

def Rule.integers : Rule → List Nat
  | .entry i m s j => [i,m,s,j]
  | .post i m s n _ => [i,m,s,n]
  | .outer i m s j _ a b => [i,m,s,j,a,b]
  | .inner i m s j a b c d => [i,m,s,j,a,b,c,d]

def Rule.facts : Rule → List Raw
  | .entry i m s j => [eq s (mul i m),eq j (.int 0)]
  | .post i m s n flag => [eq s (mul i m),le i n,eq flag (test i n),eq flag (.bool false)]
  | .outer i m s j flag a b =>
    [eq s (sum i m j),le j m,eq flag (test j m),eq flag (.bool false),eq a (succTerm i),eq b (.var a)]
  | .inner i m s j a b c d =>
    [eq s (sum i m j),eq a (succTerm s),eq b (.var a),eq c (succTerm j),eq d (.var c)]

def Rule.claim : Rule → Raw
  | .entry i m s j => eq s (sum i m j)
  | .post _ m s n _ => eq s (mul n m)
  | .outer _ m s _ _ _ b => eq s (mul b m)
  | .inner i m _ _ _ b _ d => eq b (sum i m d)

def Rule.branches : Rule → List Matrix
  | .entry .. | .post .. => [[[-1]]]
  | .outer .. => [outer0,outer1]
  | .inner .. => [inner0,inner1]

/-- A successful comparison returns an equality of the raw syntax.
    Four levels suffice for these expressions. -/
def same : (n : Nat) → (x y : Raw) → Option (PLift (x = y))
  | _+1, .var a, .var b => if h : a = b then some ⟨by rw [h]⟩ else none
  | _+1, .int a, .int b => if h : a = b then some ⟨by rw [h]⟩ else none
  | _+1, .bool a, .bool b => if h : a = b then some ⟨by rw [h]⟩ else none
  | n+1, .infixOp op a b, .infixOp op' c d => do
    if h : op = op' then
      let l ← same n a c
      let r ← same n b d
      return ⟨by rw [h,l.down,r.down]⟩
    else none
  | n+1, .app (.const a) [x], .app (.const b) [y] => do
    if h : a = b then
      let arg ← same n x y
      return ⟨by rw [h,arg.down]⟩
    else none
  | _,_,_ => none

def fits (r : Rule) (q : Question) : Bool := Id.run do
  let some table := MixedDeclarations.initialize q.decls q.premises.length | return false
  return r.integers.all (RawBounds.integers table) &&
    (same 4 r.claim q.claim).isSome &&
    r.facts.all (fun p => q.premises.any fun t => (same 4 p t).isSome)

abbrev TrueIn (env : RawGround.Env) (t : Raw) := raws 8 t env = some (.p true)
abbrev ReadsInt (env : RawGround.Env) (v : Nat → Int) (i : Nat) := env i = some (.z (v i))

variable [Meaning] {env : RawGround.Env} {v : Nat → Int} {i m j n s flag : Nat}

theorem mulValue {d : Nat} (x : ReadsInt env v i) (y : ReadsInt env v m) :
    raws (d+2) (mul i m) env = some (.z (v i * v m)) := by
  unfold mul
  rw [rawNumbers (rawVar x) (rawVar y)]
  rfl

theorem sumValue (x : ReadsInt env v i) (y : ReadsInt env v m) (z : ReadsInt env v j) :
    raws 7 (sum i m j) env = some (.z (v i * v m + v j)) := by
  unfold sum
  rw [rawNumbers (mulValue x y) (rawVar z)]
  rfl

theorem nextValue (x : ReadsInt env v i) : raws 7 (succTerm i) env = some (.z (v i+1)) := by
  unfold succTerm
  rw [rawNumbers (rawVar x) (rawInt (n := 1) (by decide))]
  rfl

theorem equalValue {t : Raw} {y : Int} (x : ReadsInt env v s) (rhs : raws 7 t env = some (.z y)) :
    TrueIn env (eq s t) ↔ v s = y := by
  unfold TrueIn eq
  rw [rawNumbers (rawVar x) rhs]
  simp [RawGround.intSource]

theorem below (x : ReadsInt env v i) (y : ReadsInt env v n) (h : TrueIn env (le i n)) : v i ≤ v n := by
  unfold TrueIn le at h
  rw [rawNumbers (rawVar x) (rawVar y)] at h
  simpa [RawGround.intSource] using h

theorem off (x : ReadsInt env v i) (y : ReadsInt env v n)
    (guarded : TrueIn env (eq flag (test i n))) (done : TrueIn env (eq flag (.bool false))) : v n ≤ v i := by
  have read : env flag = some (.b false) := by
    cases h : env flag with
    | none =>
      have bad : raws 7 (.var flag) env = none := by
        simp [raws,DirectFormula.original,RawGround.walk,h,RawGround.fromOption,RawGround.evaluator]
      change (raws 7 (.var flag) env).bind _ = some _ at done
      rw [bad] at done
      contradiction
    | some z =>
      unfold TrueIn eq at done
      rw [rawInfix (rawVar h) (show raws 7 (.bool false) env = some (.b false) from rfl)] at done
      cases z <;> try contradiction
      case b b => cases b <;> first | rfl | contradiction
  have cmp : raws 6 (.infixOp .lt (.var i) (.var n)) env = some (.p (decide (v i < v n))) := by
    rw [rawNumbers (rawVar x) (rawVar y)]
    rfl
  have flagValue : raws 7 (test i n) env = some (.b (decide (v i < v n))) := by
    unfold test
    rw [rawApp (rawOne cmp)]
    rfl
  unfold TrueIn eq at guarded
  rw [rawInfix (rawVar read) flagValue] at guarded
  by_cases less : v i < v n
  · rw [decide_eq_true less] at guarded
    contradiction
  · omega

theorem justified {r : Rule} (ok : ∀ b ∈ r.branches, Ok b)
    (ints : ∀ i ∈ r.integers, ReadsInt env v i)
    (facts : ∀ t ∈ r.facts, TrueIn env t) : TrueIn env r.claim := by
  cases r <;> simp only [Rule.integers,Rule.facts,Rule.claim,Rule.branches,List.forall_mem_cons] at ints facts ok ⊢
  case entry =>
    obtain ⟨i,m,s,j,_⟩ := ints
    obtain ⟨previous,initial,_⟩ := facts
    apply (equalValue s (sumValue i m j)).mpr
    rw [(equalValue s (mulValue i m)).mp previous,
      (equalValue j (rawInt (n := 0) (by decide))).mp initial,Int.add_zero]
  case post =>
    obtain ⟨i,m,s,n,_⟩ := ints
    obtain ⟨previous,upper,tested,done,_⟩ := facts
    apply (equalValue s (mulValue n m)).mpr
    rw [(equalValue s (mulValue i m)).mp previous, Int.le_antisymm (below i n upper) (off i n tested done)]
  case outer =>
    obtain ⟨i,m,s,j,a,b,_⟩ := ints
    obtain ⟨previous,upper,tested,done,step,assign,_⟩ := facts
    have aside := outerEquation ok.1 ok.2.1 _ _ (below j m upper) (off j m tested done)
    apply (equalValue s (mulValue b m)).mpr
    rw [(equalValue s (sumValue i m j)).mp previous,
      (equalValue b (rawVar a)).mp assign,(equalValue a (nextValue i)).mp step,aside,
      Int.add_mul,Int.one_mul]
  case inner =>
    obtain ⟨i,m,s,j,a,b,c,d,_⟩ := ints
    obtain ⟨previous,step,assign,inc,next,_⟩ := facts
    exact (equalValue b (sumValue i m d)).mpr (innerEquation ok.1 ok.2.1 _ _ _ _ _ _ _
      ((equalValue s (sumValue i m j)).mp previous)
      ((equalValue a (nextValue s)).mp step)
      ((equalValue b (rawVar a)).mp assign)
      ((equalValue c (nextValue j)).mp inc)
      ((equalValue d (rawVar c)).mp next))

theorem established {r : Rule} {q : Question} (used : fits r q = true)
    (ok : ∀ b ∈ r.branches, Ok b) : q.Holds 8 := by
  intro rho typed hyps
  cases built : MixedDeclarations.initialize q.decls q.premises.length with
  | none => simp [fits,built] at used
  | some table =>
    simp [fits,built,List.all_eq_true,List.any_eq_true] at used
    obtain ⟨⟨declared,claim⟩,facts⟩ := used
    have bound := RawBounds.source_binding _ _ _ built rho typed
    rw [← ((same 4 _ _).get claim).down]
    apply justified ok (fun i h => bound i (declared i h))
    intro p hp
    obtain ⟨t,ht,hit⟩ := facts p hp
    rw [((same 4 _ _).get hit).down]
    exact hyps t ht

end Makoto.S1.Raw.Full.Goal.Cert.Product
