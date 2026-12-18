import LocalLookupPlan

/-!
Print the modeled condition and check the exact expression inside
the caller's if. Record the order of evaluated subexpressions.
A comparison without a nonempty, equal-sized pair gets stuck.
-/
namespace NativeProof.LocalPredicate
open LocalLookup (Candidate legal breaks comparison candidates scan)
open GetAllocation (Bytes)
open SearchRead (Chain)

inductive Test where
  | lengths
  | empty
  | compare
  deriving DecidableEq, Repr

inductive Expr where
  | atom (t : Test)
  | both (a b : Expr)
  | either (a b : Expr)

def render : Expr → String
  | .atom .lengths => "k.len == key.f0.len"
  | .atom .empty => "!k.len"
  | .atom .compare => "!memcmp(k.ptr, key.f0.ptr, k.len)"
  | .both a b => "(" ++ render a ++ " && " ++ render b ++ ")"
  | .either a b => "(" ++ render a ++ " || " ++ render b ++ ")"

def guardExpr : Expr := .both (.atom .lengths) (.either (.atom .empty) (.atom .compare))

theorem spelling : render guardExpr = @caller@ := by decide +kernel

abbrev Result := Option (Bool × List Test)

def eval (n width code : Nat) : Expr → Result
  | .atom .lengths => some (n == width, [.lengths])
  | .atom .empty => some (n == 0, [.empty])
  | .atom .compare =>
    if n = width ∧ n ≠ 0 ∧ (code = 1 ∨ code = 2) then
      some (code == 2, [.compare])
    else none
  | .both a b => do
    let (v, left) ← eval n width code a
    if !v then return (false, left)
    let (w, right) ← eval n width code b
    return (w, left ++ right)
  | .either a b => do
    let (v, left) ← eval n width code a
    if v then return (true, left)
    let (w, right) ← eval n width code b
    return (w, left ++ right)

def path (n width : Nat) : List Test :=
  if n ≠ width then [.lengths]
  else if n = 0 then [.lengths, .empty]
  else [.lengths, .empty, .compare]

theorem shortCircuit {n width code : Nat} (ok : legal n width code = true) :
    eval n width code guardExpr = some (breaks n width code, path n width) := by
  by_cases len : n = width
  · subst width
    by_cases zero : n = 0
    · subst n
      rfl
    · have valid : code = 1 ∨ code = 2 := by simpa [legal, zero] using ok
      simp [eval, guardExpr, path, breaks, zero, valid]
  · simp [eval, guardExpr, path, breaks, len]

def Agrees (width : Nat) (p : Candidate) :=
  let n := p.2.1.length
  eval n width p.2.2 guardExpr = some (breaks n width p.2.2, path n width)

theorem reached (k : Bytes) (xs : Chain) (i : Nat) :
    ∀ p ∈ (scan k i xs).2, Agrees k.length p := by
  induction xs generalizing i with
  | nil => simp [scan]
  | cons e xs ih =>
    obtain ⟨a,v⟩ := e
    have good : legal a.length k.length (comparison a k) = true := by
      unfold legal comparison
      split
      · rfl
      · split <;> rfl
    intro p mem
    rw [scan] at mem
    rcases List.mem_cons.mp mem with head | tail
    · subst p
      simpa [Agrees] using shortCircuit good
    · cases h : breaks a.length k.length (comparison a k) with
      | false =>
        simp only [h, Bool.false_eq_true, if_false] at tail
        exact ih (i+1) _ tail
      | true => simp [h] at tail

def projected := LocalCaller.plan.flatMap fun o =>
  o.probes.flatMap fun p => path p.2.1.length o.steps.length

theorem coverage :
    projected.count .lengths = 56 ∧ projected.count .empty = 40 ∧
    projected.count .compare = 38 := by decide +kernel

theorem controls :
    let early : Expr := .both (.atom .lengths) (.either (.atom .compare) (.atom .empty))
    let unguarded : Expr := .either (.atom .lengths) (.either (.atom .empty) (.atom .compare))
    eval 0 0 0 guardExpr = some (true, [.lengths,.empty]) ∧ eval 0 0 0 early = none ∧
    eval 3 1 0 guardExpr = some (false, [.lengths]) ∧ eval 3 1 0 unguarded = none ∧
    eval 3 3 0 guardExpr = none ∧ eval 3 3 2 guardExpr = some (true, [.lengths,.empty,.compare]) := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``spelling
  checkNativeProofAxioms ``shortCircuit
  checkNativeProofAxioms ``reached
  checkNativeProofAxioms ``coverage
  checkNativeProofAxioms ``controls

end NativeProof.LocalPredicate
