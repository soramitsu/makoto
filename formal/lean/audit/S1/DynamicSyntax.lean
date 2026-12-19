/-! Parameters shared by the dynamic array-loan decoder and semantics.
The type widths constrain the literals. The proof must still check each
executed index, each slice, and the decrease at every back edge. -/
namespace Makoto.S1.Dynamic

inductive Mode where
  | element
  | slice (hi pos : Nat)
  deriving DecidableEq

inductive Form where
  | branch (limit : Nat)
  | loop (limit inv delta : Nat)
  | recur (limit delta : Nat)
  deriving DecidableEq

structure Shape where
  n : Nat
  x : Nat
  mode : Mode
  form : Form
  deriving DecidableEq

def Mode.Bounded : Mode → Prop
  | .element => True
  | .slice hi pos => hi < 2^64 ∧ pos < 2^64

def Form.Bounded : Form → Prop
  | .branch l => 0 < l ∧ l < 2^64
  | .loop l v d => 0 < l ∧ l < 2^64 ∧ 0 < v ∧ v < 2^64 ∧ d < 2^64
  | .recur l d => 0 < l ∧ l < 2^64 ∧ d < 2^64

def Shape.Bounded (s : Shape) :=
  s.n ≤ 65535 ∧ s.x < 256 ∧ s.mode.Bounded ∧ s.form.Bounded

instance (m : Mode) : Decidable m.Bounded := by
  cases m <;> simp only [Mode.Bounded] <;> infer_instance

instance (f : Form) : Decidable f.Bounded := by
  cases f <;> simp only [Form.Bounded] <;> infer_instance

instance (s : Shape) : Decidable s.Bounded := by
  unfold Shape.Bounded
  infer_instance

end Makoto.S1.Dynamic
