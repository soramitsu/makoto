import ChainSyntax

/-! Parameterised arrays, computed half-open ranges and structured
control flow. A branch rejoins before its continuation. Each call
has its own allocation attempt, independent of the enclosing tests. -/
namespace Makoto.S1.Forest

structure Arg where
  root : Nat
  lo : Nat
  hi : Nat
  deriving DecidableEq

structure Call where
  a : Arg
  b : Arg
  c : Arg
  deriving DecidableEq

inductive Code where
  | done
  | call (g : Call) (rest : Code)
  | branch (limit : Nat) (yes no rest : Code)
  deriving DecidableEq

inductive Form where
  | straight (limit : Nat)
  | loop (limit invariant : Nat)
  | recur (limit : Nat)
  deriving DecidableEq

structure Shape where
  sizes : List Nat
  form : Form
  code : Code
  posts : List (Nat × Nat)
  deriving DecidableEq

def size (ns : List Nat) (i : Nat) := ns[i]?.getD 0

def Shape.PostsOK (q : Shape) :=
  ∀ item ∈ q.posts, size q.sizes item.1 = item.2

instance (q : Shape) : Decidable q.PostsOK := by unfold Shape.PostsOK; infer_instance

def Arg.Bounded (a : Arg) (n : Nat) :=
  a.root < n ∧ a.lo < 2^64 ∧ a.hi < 2^64

def Call.Bounded (g : Call) (n : Nat) :=
  g.a.Bounded n ∧ g.b.Bounded n ∧ g.c.Bounded n ∧
  g.a.root ≠ g.b.root ∧ g.a.root ≠ g.c.root ∧ g.b.root ≠ g.c.root

def Code.Bounded (n : Nat) : Code → Prop
  | .done => True
  | .call g more => g.Bounded n ∧ more.Bounded n
  | .branch t y z more => t < 2^64 ∧ y.Bounded n ∧ z.Bounded n ∧ more.Bounded n

def Form.limit : Form → Nat
  | .straight l | .loop l _ | .recur l => l

def Form.count : Form → Nat
  | .straight l => l+1
  | .loop _ v => v
  | .recur l => l

def Form.Ok : Form → Prop
  | .loop l v => l ≤ v
  | _ => True

def Shape.Bounded (q : Shape) :=
  (∀ n ∈ q.sizes, n ≤ 65535) ∧ q.form.limit < 2^64 ∧ q.form.count ≤ 2^64 ∧
    (match q.form with | .loop _ v => v < 2^64 | _ => True) ∧ q.code.Bounded q.sizes.length

def Arg.Fits (a : Arg) (ns : List Nat) (k : Nat) :=
  a.lo < a.hi ∧ k + a.hi ≤ size ns a.root

def Call.Fits (g : Call) (ns : List Nat) (k : Nat) :=
  g.a.Fits ns k ∧ g.b.Fits ns k ∧ g.c.Fits ns k

def Code.Fits (ns : List Nat) (k : Nat) : Code → Prop
  | .done => True
  | .call g more => g.Fits ns k ∧ more.Fits ns k
  | .branch t y z more =>
    (if k < t then y.Fits ns k else z.Fits ns k) ∧ more.Fits ns k

def Shape.Safe (q : Shape) :=
  q.form.Ok ∧ ∀ k < q.form.count, q.code.Fits q.sizes k

instance (a : Arg) (n : Nat) : Decidable (a.Bounded n) := by unfold Arg.Bounded; infer_instance
instance (g : Call) (n : Nat) : Decidable (g.Bounded n) := by unfold Call.Bounded; infer_instance
instance decideBounded (n : Nat) : (c : Code) → Decidable (c.Bounded n)
  | .done => isTrue True.intro
  | .call g more =>
    letI := decideBounded n more
    by rw [Code.Bounded]; infer_instance
  | .branch _ y z more =>
    letI := decideBounded n y
    letI := decideBounded n z
    letI := decideBounded n more
    by rw [Code.Bounded]; infer_instance

instance (q : Shape) : Decidable q.Bounded := by unfold Shape.Bounded; split <;> infer_instance

instance (a : Arg) (ns : List Nat) (k : Nat) : Decidable (a.Fits ns k) := by
  unfold Arg.Fits; infer_instance
instance (g : Call) (ns : List Nat) (k : Nat) : Decidable (g.Fits ns k) := by
  unfold Call.Fits; infer_instance
instance decideFits (ns : List Nat) (k : Nat) : (c : Code) → Decidable (c.Fits ns k)
  | .done => isTrue True.intro
  | .call g more =>
    letI := decideFits ns k more
    by rw [Code.Fits]; infer_instance
  | .branch _ y z more =>
    letI := decideFits ns k y
    letI := decideFits ns k z
    letI := decideFits ns k more
    by rw [Code.Fits]; split <;> infer_instance

instance (f : Form) : Decidable f.Ok := by cases f <;> unfold Form.Ok <;> infer_instance
instance (q : Shape) : Decidable q.Safe := by unfold Shape.Safe; infer_instance

end Makoto.S1.Forest
