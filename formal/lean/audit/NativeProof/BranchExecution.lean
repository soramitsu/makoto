import audit.NativeProof.MixedReceipt
import audit.NativeProof.RawGroundInfix

namespace NativeProof.BranchExecution
open RawGround

inductive Arith where | add | sub | mul deriving DecidableEq
inductive Expr where
  | lit (z : Int)
  | lift (slot : Nat)
  | binary (op : Arith) (a b : Expr)

def Arith.value : Arith → Int → Int → Int
  | .add => (·+·) | .sub => (·-·) | .mul => (·*·)
def Arith.token : Arith → Infix | .add => .add | .sub => .sub | .mul => .mul

def Expr.value (locals : Nat → Int) : Expr → Int
  | .lit z => z | .lift i => locals i
  | .binary op a b => op.value (a.value locals) (b.value locals)

def Expr.raw (ids : Nat → Nat) : Expr → Raw
  | .lit z => .int z | .lift i => .var (ids i)
  | .binary op a b => .infixOp op.token (a.raw ids) (b.raw ids)

/-- Only initialized i32 locals can be lifted. The independent raw evaluator
also needs sufficient fuel and signed-128 representable literal syntax. -/
def Expr.ready (ids : Nat → Nat) (env : Env) (locals : Nat → Int) : Nat → Expr → Prop
  | 0,_ => False
  | _+1,.lit z => -(2^127) ≤ z ∧ z < 2^127
  | _+1,.lift i => env (ids i) = some (.z (locals i))
  | f+1,.binary _ a b => a.ready ids env locals f ∧ b.ready ids env locals f

private theorem combineInts (f : Nat) (k : Infix) (a b : Raw) (env : Env) (x y : Int)
    (l : DirectFormula.original f a env = some (.z x))
    (r : DirectFormula.original f b env = some (.z y))
    (eager : early k (.z x) = none) :
    DirectFormula.original (f+1) (.infixOp k a b) env = intSource k x y := by
  change (DirectFormula.original f a env).bind (fun v => match early k v with
    | some q => some q | none => (DirectFormula.original f b env).bind (combine (evaluator sourceInstruction) k v)) = _
  rw [l,r]
  simp only [Option.bind_some,eager]
  exact integer_source k x y

theorem expression (e : Expr) (ids : Nat → Nat) (env : Env) (locals : Nat → Int) (f : Nat)
    (ok : e.ready ids env locals f) :
    DirectFormula.original f (e.raw ids) env = some (.z (e.value locals)) := by
  induction e generalizing f with
  | lit z =>
    cases f with
    | zero => contradiction
    | succ f =>
      change (if -(2^127) ≤ z ∧ z < 2^127 then some (V.z z) else none) = _
      exact if_pos ok
  | lift i =>
    cases f with
    | zero => contradiction
    | succ f =>
      change fromOption (evaluator sourceInstruction) (env (ids i)) = _
      rw [show env (ids i) = some (.z (locals i)) from ok]; rfl
  | binary op a b ha hb =>
    cases f with
    | zero => contradiction
    | succ f =>
      have h := combineInts f op.token _ _ env _ _ (ha f ok.1) (hb f ok.2) (by cases op <;> rfl)
      cases op <;> exact h

structure Assertion where
  left : Expr
  right : Expr

def Assertion.eval (p : Assertion) (locals : Nat → Int) := decide (p.right.value locals ≤ p.left.value locals)
def Assertion.raw (p : Assertion) (ids : Nat → Nat) := Raw.infixOp .ge (p.left.raw ids) (p.right.raw ids)

theorem assertion (p : Assertion) (ids : Nat → Nat) (env : Env) (locals : Nat → Int) (f : Nat)
    (l : p.left.ready ids env locals f) (r : p.right.ready ids env locals f) :
    DirectFormula.original (f+1) (p.raw ids) env = some (.p (p.eval locals)) :=
  combineInts f .ge _ _ env _ _ (expression _ _ _ _ _ l) (expression _ _ _ _ _ r) rfl

/-- The executable comparison loads its ordered operands. The selected
assertion records one observation only on the indicated arm of the If. -/
def observations (lhs rhs : Nat) (arm : Bool) (p : Assertion) (locals : Nat → Int) : List Bool :=
  let guard := decide (locals rhs ≤ locals lhs)
  if guard = arm then [p.eval locals] else []

theorem asserted_on_path (lhs rhs : Nat) (arm : Bool) (p : Assertion) (locals : Nat → Int)
    (valid : decide (locals rhs ≤ locals lhs) = arm → p.eval locals = true) :
    ∀ b ∈ observations lhs rhs arm p locals, b = true := by
  intro b mem
  simp only [observations] at mem
  split at mem
  · rename_i selected
    exact (List.mem_singleton.mp mem).trans (valid selected)
  · contradiction


def rangeHyp (id : Nat) : Raw :=
  .infixOp .and (.infixOp .le (.int (-2147483648)) (.var id))
                (.infixOp .le (.var id) (.int 2147483647))

def assignmentHyp (dst a b : Nat) : Raw :=
  .infixOp .eq (.var dst) (.app (.const "decide") [.infixOp .ge (.var a) (.var b)])

def selectedHyp (dst : Nat) (side : Bool) : Raw := .infixOp .eq (.var dst) (.bool side)

private theorem atLocal {id f : Nat} {env : Env} {v : V} (h : env id = some v) :
    DirectFormula.original (f+1) (.var id) env = some v := by
  change fromOption (evaluator sourceInstruction) (env id) = _
  rw [h]; rfl

theorem range_holds (env : Env) (i : Nat) (x : Int) (read : env i = some (.z x))
    (minBound : -2147483648 ≤ x) (maxBound : x ≤ 2147483647) :
    DirectFormula.original 32 (rangeHyp i) env = some (.p true) := by
  have lower := combineInts 30 .le (.int (-2147483648)) (.var i) env _ x rfl (atLocal read) rfl
  have upper := combineInts 30 .le (.var i) (.int 2147483647) env x _ (atLocal read) rfl rfl
  simp only [intSource,decide_eq_true minBound, decide_eq_true maxBound] at lower upper
  change (DirectFormula.original 31 _ env).bind (fun v => match early .and v with
    | some q => some q | none => (DirectFormula.original 31 _ env).bind (combine (evaluator sourceInstruction) .and v)) = _
  rw [lower,upper]; rfl

theorem assignment_holds (env : Env) (a b dst : Nat) (x y : Int)
    (left : env a = some (.z x)) (right : env b = some (.z y))
    (written : env dst = some (.b (decide (x≥y)))) :
    DirectFormula.original 32 (assignmentHyp dst a b) env = some (.p true) := by
  have g := combineInts 29 .ge (.var a) (.var b) env x y (atLocal left) (atLocal right) rfl
  change DirectFormula.original 30 _ env = some (.p (decide (x≥y))) at g
  have coerced : DirectFormula.original 31 (.app (.const "decide") [.infixOp .ge (.var a) (.var b)]) env =
      some (.b (decide (x≥y))) := by
    change ((DirectFormula.original 30 (.infixOp .ge (.var a) (.var b)) env).bind (fun v => some [v])).bind _ = _
    rw [g]; rfl
  change (DirectFormula.original 31 _ env).bind (fun v => match early .eq v with
    | some q => some q | none => (DirectFormula.original 31 _ env).bind (combine (evaluator sourceInstruction) .eq v)) = _
  rw [atLocal written,coerced]
  cases decide (x≥y) <;> rfl

theorem selected_holds (env : Env) (dst : Nat) (side : Bool) (read : env dst = some (.b side)) :
    DirectFormula.original 32 (selectedHyp dst side) env = some (.p true) := by
  change (DirectFormula.original 31 (.var dst) env).bind (fun v => match early .eq v with
    | some q => some q | none => (DirectFormula.original 31 (.bool side) env).bind (combine (evaluator sourceInstruction) .eq v)) = _
  rw [atLocal read]
  cases side <;> rfl

end NativeProof.BranchExecution
