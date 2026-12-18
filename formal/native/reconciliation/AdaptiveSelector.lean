import Std

/-!
Executable Core fragment for reconciliation::mixed_kinds. Slot 0 is its
sole, immutable slice. Only its length and elements are observable. Reads
and usize additions fail explicitly. Variables missing from the store are
uninitialized, and a missing result (including insufficient fuel) is failure.
The companion audit reifies the three archived bodies and checks identity
with 'released'. No invariant or decreases annotation is used as a premise.
-/
namespace NiuePay.Selector
set_option autoImplicit false
set_option maxRecDepth 8192

abbrev Bytes := Nat → BitVec 8
inductive Value where
  | size (x : Nat)
  | byte (x : BitVec 8)
  | flag (x : Bool)

abbrev Env := Nat → Option Value

def put (e : Env) (j : Nat) (v : Value) : Env :=
  fun k => if k = j then some v else e k

inductive Expr where
  | length
  | copy (slot : Nat)
  | imm (x : Nat)
  | flag (x : Bool)
  | bound (index : Nat)
  | load (index : Nat)
  | lt (src amount : Nat)
  | ne (left right : Nat)
  | ge (src amount : Nat)
  | add (src amount : Nat)

def eval (n : Nat) (kind : Bytes) (e : Env) : Expr → Option Value
  | .length => some (.size n)
  | .copy j => e j
  | .imm x => if x < 2^64 then some (.size x) else none
  | .flag b => some (.flag b)
  | .bound j => do
      let .size i ← e j | none
      if i < n then some (.size i) else none
  | .load j => do
      let .size i ← e j | none
      if i < n then some (.byte (kind i)) else none
  | .lt j x => do
      let .size a ← e j | none
      some (.flag (decide (a < x)))
  | .ne j k => do
      let .byte a ← e j | none
      let .byte b ← e k | none
      some (.flag (decide (a ≠ b)))
  | .ge j x => do
      let .size a ← e j | none
      some (.flag (decide (x ≤ a)))
  | .add j x => do
      let .size a ← e j | none
      if a + x < 2^64 then some (.size (a + x)) else none

inductive Stmt where
  | write (dst : Nat) (expr : Expr)
  | branch (cond : Nat) (yes : List Stmt)
  | ret (expr : Expr)

inductive State where
  | next (e : Env)
  | done (b : Bool)

def block (n : Nat) (kind : Bytes) : List Stmt → Env → Option State
  | [], e => some (.next e)
  | .write j rhs :: ss, e => do
      let x ← eval n kind e rhs
      block n kind ss (put e j x)
  | .branch c yes :: ss, e => do
      let .flag b ← e c | none
      if b then
        match ← block n kind yes e with
        | .next e' => block n kind ss e'
        | .done b' => some (.done b')
      else block n kind ss e
  | .ret expr :: _, e => do
      let .flag b ← eval n kind e expr | none
      some (.done b)

structure Program where
  before : List Stmt
  head : List Stmt
  cond : Nat
  body : List Stmt
  after : List Stmt

def released : Program where
  before := [.write 1 .length, .write 2 (.lt 1 1024), .branch 2 [.ret (.flag false)],
    .write 3 (.imm 0), .write 4 (.imm 0)]
  head := [.write 5 (.lt 3 256)]
  cond := 5
  body := [.write 6 (.bound 3), .write 7 (.load 6), .write 8 (.add 3 1),
    .write 9 (.bound 8), .write 10 (.load 9), .write 11 (.ne 7 10),
    .branch 11 [.write 12 (.copy 4), .write 13 (.add 12 1), .write 4 (.copy 13)],
    .write 14 (.copy 3), .write 15 (.add 14 1), .write 3 (.copy 15)]
  after := [.write 16 (.ge 4 96), .ret (.copy 16)]

def loop (p : Program) (n : Nat) (kind : Bytes) : Nat → Env → Option Bool
  | fuel, e => do
      let .next h ← block n kind p.head e | none
      let .flag run ← h p.cond | none
      if run then
        match fuel with
        | 0 => none
        | fuel'+1 =>
          let .next e' ← block n kind p.body h | none
          loop p n kind fuel' e'
      else
        let .done b ← block n kind p.after h | none
        some b

def execute (p : Program) (n : BitVec 64) (kind : Bytes) : Option Bool := do
  match ← block n.toNat kind p.before (fun _ => none) with
  | .done b => some b
  | .next e => loop p n.toNat kind 256 e

def changes (kind : Bytes) : Nat → Nat
  | 0 => 0
  | i+1 => changes kind i + if kind i ≠ kind (i+1) then 1 else 0

theorem changes_le (kind : Bytes) (i : Nat) : changes kind i ≤ i := by
  induction i with
  | zero => simp [changes]
  | succ i ih =>
    rw [changes]
    split <;> omega

def Live (kind : Bytes) (i : Nat) (e : Env) :=
  e 3 = some (.size i) ∧ e 4 = some (.size (changes kind i))

theorem advance {n i : Nat} {kind : Bytes} {e : Env}
    (hn : 1024 ≤ n) (hi : i < 256) (he : Live kind i e) :
    ∃ e', block n kind released.body e = some (.next e') ∧ Live kind (i+1) e' := by
  have a : i < n := by omega
  have b : i+1 < n := by omega
  have c : i+1 < 2^64 := by omega
  have d : changes kind i + 1 < 2^64 := by have := changes_le kind i; omega
  simp [released, block, eval, put, he.1, he.2, a, b, c, d]
  by_cases h : kind i = kind (i+1) <;> simp [h, Live, put, he.2, changes]

theorem run {n i : Nat} {kind : Bytes} {e : Env} (fuel : Nat)
    (hn : 1024 ≤ n) (hi : i + fuel = 256) (he : Live kind i e) :
    loop released n kind fuel e = some (decide (96 ≤ changes kind 256)) := by
  induction fuel generalizing i e with
  | zero =>
    have : i = 256 := by omega
    subst i
    rw [loop]
    simp [released, block, eval, put, he.1, he.2]
  | succ fuel ih =>
    have bound : i < 256 := by omega
    let h := put e 5 (.flag true)
    have live : Live kind i h := by simp [Live, h, put, he.1, he.2]
    obtain ⟨e', step, post⟩ := advance hn bound live
    rw [loop]
    have head : block n kind released.head e = some (.next h) := by
      simp [released, block, eval, he.1, bound, h]
    have guard : h released.cond = some (.flag true) := rfl
    simp [head, guard, step, ih (by omega : i+1 + fuel = 256) post]

theorem exactResult (n : BitVec 64) (kind : Bytes) :
    execute released n kind = some (decide (1024 ≤ n.toNat ∧ 96 ≤ changes kind 256)) := by
  by_cases hn : n.toNat < 1024
  · have early : block n.toNat kind released.before (fun _ => none) = some (.done false) := by
      simp [released, block, eval, put, hn]
    simp [execute, early, Nat.not_le.mpr hn]
  · have start : ∃ e, block n.toNat kind released.before (fun _ => none) = some (.next e)
                      ∧ Live kind 0 e := by
      simp [released, block, eval, put, hn, Live, changes]
    obtain ⟨e, enter, live⟩ := start
    have big := Nat.le_of_not_lt hn
    simp [execute, enter, big, run 256 big rfl live]

/-- Each normalized SIMD lane contributes the zero-extended mismatch bit. -/
def lane (kind : Bytes) (acc : BitVec 64) (j : Nat) : BitVec 64 :=
  acc + if kind j = kind (j+1) then 0 else 1

def sample (kind : Bytes) (order : List Nat) := order.foldl (lane kind) 0

theorem ascending (kind : Bytes) (i : Nat) :
    sample kind (List.range i) = BitVec.ofNat 64 (changes kind i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.range_succ, sample, List.foldl_append, List.foldl_cons, List.foldl_nil,
        changes, BitVec.ofNat_add]
    unfold sample at ih
    rw [ih]
    unfold lane
    by_cases h : kind i = kind (i+1) <;> simp [h]

theorem exactSample (kind : Bytes) (order : List Nat) (perm : order.Perm (List.range 256)) :
    (sample kind order).toNat = changes kind 256 := by
  have eq : sample kind order = sample kind (List.range 256) := by
    apply perm.foldl_eq'
    intro x _ y _ z
    unfold lane
    rw [BitVec.add_assoc, BitVec.add_assoc]
    exact congrArg (z + ·) (BitVec.add_comm _ _)
  rw [eq, ascending, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := changes_le kind 256
  omega

theorem matchesSample (n : BitVec 64) (kind : Bytes) (order : List Nat)
    (perm : order.Perm (List.range 256)) :
    execute released n kind =
      some (decide (1024 ≤ n.toNat ∧ 96 ≤ (sample kind order).toNat)) := by
  rw [exactResult, exactSample kind order perm]

#print axioms exactResult
#print axioms changes_le
#print axioms exactSample
#print axioms matchesSample

end NiuePay.Selector
