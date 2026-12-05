import audit.NativeProof.CountdownArguments

namespace NativeProof.ScopedWordCore

structure Args where
  data : List Int
  offset : Int
  count : Int

def Args.previous (a : Args) (delta : Int) : Args := {a with count := a.count - delta}
def rank (a : Args) : Nat := (a.count+1).toNat

/-- The Core parameter selects Seq<u8>, whose element condition is implicit
in the emitted domain alongside the explicit specification requirements. -/
def bytesOK (data : List Int) : Prop :=
  ∀ i : Int, 0 ≤ i → i < Makoto.Seq.len data → 0 ≤ Makoto.Seq.get data i ∧ Makoto.Seq.get data i ≤ 255

def domain (limit : Int) (a : Args) : Prop :=
  bytesOK a.data ∧ ((0 ≤ a.offset ∧ (0 ≤ a.count ∧ a.count ≤ limit)) ∧ a.offset + a.count ≤ Makoto.Seq.len a.data)

inductive Ty where | seq | num | truth
abbrev Ty.Val : Ty → Type | .seq => List Int | .num => Int | .truth => Prop

/-- The release reader retains binder identities, resolves checked parameter
slots, and checks the Core type and arity of each constructor before lifting. -/
inductive Expr : Ty → Type where
  | data : Expr .seq
  | offset : Expr .num
  | count : Expr .num
  | literal (n : Int) : Expr .num
  | bound (id : Nat) : Expr .num
  | plus : Expr .num → Expr .num → Expr .num
  | minus : Expr .num → Expr .num → Expr .num
  | times : Expr .num → Expr .num → Expr .num
  | div : Expr .num → Expr .num → Expr .num
  | mod : Expr .num → Expr .num → Expr .num
  | lt : Expr .num → Expr .num → Expr .truth
  | equal : Expr .num → Expr .num → Expr .truth
  | le : Expr .num → Expr .num → Expr .truth
  | both : Expr .truth → Expr .truth → Expr .truth
  | length : Expr .seq → Expr .num
  | get : Expr .seq → Expr .num → Expr .num
  | lift : Expr .num → Expr .num
  | cast (bits : Nat) : Expr .num → Expr .num
  | bor : Nat → Expr .num → Expr .num → Expr .num
  | band : Nat → Expr .num → Expr .num → Expr .num
  | shlWrap : Nat → Expr .num → Expr .num → Expr .num
  | ite : Expr .truth → Expr s → Expr s → Expr s
  | letv (id : Nat) : Expr .num → Expr s → Expr s
  | scalarCall (fn : Nat) : Expr .num → Expr .num
  | predCall (fn : Nat) : Expr .seq → Expr .num → Expr .num → Expr .truth
  | call (fn : Nat) : Expr .seq → Expr .num → Expr .num → Expr .num

abbrev Locals := Nat → Int
abbrev Calls := Nat → Args → Int
def assign (env : Locals) (id : Nat) (v : Int) : Locals := fun key => if key = id then v else env key
def shift (width : Nat) (value amount : Int) := (value * Makoto.pow2 amount) % ((2 : Int)^width)

noncomputable def eval (calls : Calls) (a : Args) (env : Locals) : Expr s → s.Val
  | .data => a.data | .offset => a.offset | .count => a.count | .literal n => n | .bound id => env id
  | .plus x y => eval calls a env x + eval calls a env y
  | .minus x y => eval calls a env x - eval calls a env y
  | .times x y => eval calls a env x * eval calls a env y
  | .div x y => eval calls a env x / eval calls a env y
  | .mod x y => eval calls a env x % eval calls a env y
  | .lt x y => eval calls a env x < eval calls a env y
  | .equal x y => eval calls a env x = eval calls a env y
  | .le x y => eval calls a env x ≤ eval calls a env y
  | .both x y => (eval calls a env x) ∧ (eval calls a env y)
  | .length x => Makoto.Seq.len (eval calls a env x)
  | .get xs i => Makoto.Seq.get (eval calls a env xs) (eval calls a env i)
  | .lift x | .cast _ x => eval calls a env x
  | .bor w x y => Makoto.bor w false (eval calls a env x) (eval calls a env y)
  | .band w x y => Makoto.band w false (eval calls a env x) (eval calls a env y)
  | .shlWrap w x y => shift w (eval calls a env x) (eval calls a env y)
  | .ite g x y => @ite _ (eval calls a env g) (Classical.propDecidable _) (eval calls a env x) (eval calls a env y)
  | .letv id rhs body => eval calls a (assign env id (eval calls a env rhs)) body
  | .scalarCall fn n => calls fn {a with count := eval calls a env n}
  | .predCall fn xs pos n => calls fn ⟨eval calls a env xs,eval calls a env pos,eval calls a env n⟩ = 1
  | .call fn xs pos n => calls fn ⟨eval calls a env xs,eval calls a env pos,eval calls a env n⟩

/-- The well-definedness checks for every operation that can fail in this
fragment. A conditional checks only its actual branch. The callee policy
can require the selected declaration, its source domain and a strict rank. -/
noncomputable def safe (calls : Calls) (allow : Nat → Args → Prop) (a : Args) (env : Locals) : Expr s → Prop
  | .data | .offset | .count | .literal _ | .bound _ => True
  | .plus x y | .minus x y | .times x y | .equal x y | .le x y | .lt x y =>
    safe calls allow a env x ∧ safe calls allow a env y
  | .div x y | .mod x y => safe calls allow a env x ∧ safe calls allow a env y ∧ eval calls a env y ≠ 0
  | .both x y => safe calls allow a env x ∧ (eval calls a env x → safe calls allow a env y)
  | .length x | .lift x => safe calls allow a env x
  | .cast w x => safe calls allow a env x ∧ 0 ≤ eval calls a env x ∧ eval calls a env x < (2:Int)^w
  | .bor _ x y | .band _ x y => safe calls allow a env x ∧ safe calls allow a env y
  | .get xs i => safe calls allow a env xs ∧ safe calls allow a env i ∧
    0 ≤ eval calls a env i ∧ eval calls a env i < Makoto.Seq.len (eval calls a env xs)
  | .shlWrap w x y => safe calls allow a env x ∧ safe calls allow a env y ∧
    0 ≤ eval calls a env y ∧ eval calls a env y < (w:Int)
  | .ite g x y => safe calls allow a env g ∧
    ((eval calls a env g) → safe calls allow a env x) ∧ (¬(eval calls a env g) → safe calls allow a env y)
  | .letv id v b => safe calls allow a env v ∧ safe calls allow a (assign env id (eval calls a env v)) b
  | .scalarCall fn n => safe calls allow a env n ∧ allow fn {a with count := eval calls a env n}
  | .call fn xs pos n | .predCall fn xs pos n => safe calls allow a env xs ∧ safe calls allow a env pos ∧ safe calls allow a env n ∧
    allow fn ⟨eval calls a env xs,eval calls a env pos,eval calls a env n⟩

theorem scoped_argument (calls : Calls) (a : Args) (env : Locals) (id : Nat) (delta : Int) :
    eval calls a env (.letv id (.minus .count (.literal delta)) (.bound id)) = a.count-delta := by
  simp [eval,assign]

/-- Reducing a positive prefix by a positive in-range stride preserves
its sequence and offset, its complete domain, and strictly decreases the measure. -/
theorem alias_step {limit delta : Int} (a : Args) (within : domain limit a)
    (positive : 1 ≤ delta) (room : delta ≤ a.count) :
    domain limit (a.previous delta) ∧ rank (a.previous delta) < rank a ∧
      0 ≤ a.offset+(a.count-delta) ∧ a.offset+(a.count-delta) < Makoto.Seq.len a.data := by
  rcases within with ⟨bytes,⟨atLo,countLo,countHi⟩,endHi⟩
  have strict : rank (a.previous delta) < rank a := by
    apply Descent.edge_decreases (.scalar _ _ (by omega) (by omega))
  exact ⟨⟨bytes,⟨atLo,by dsimp [Args.previous]; omega,by dsimp [Args.previous]; omega⟩,
    by dsimp [Args.previous]; omega⟩,strict,by omega,by omega⟩

/-- Quotient recursion keeps the nonnegative input domain. Sequence and offset
may change independently of the scalar rank. -/
theorem quotient_step {d : Int} (a b : Args) (argument : b.count = a.count / d)
    (large : d ≤ a.count) (divisor : 2 ≤ d) :
    0 ≤ b.count ∧ b.count < a.count ∧ rank b < rank a := by
  have positive : 1 ≤ a.count := by omega
  have result := Descent.edge_decreases (Descent.Edge.quotient a.count d positive divisor)
  have lo : 0 ≤ a.count / d := Int.ediv_nonneg (by omega) (by omega)
  dsimp [rank]
  rw [argument]
  exact ⟨lo,by omega,result⟩

end NativeProof.ScopedWordCore
