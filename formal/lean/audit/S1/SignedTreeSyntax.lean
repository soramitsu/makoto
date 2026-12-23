import SplitMixSyntax
import ProjectionProof

/-! A sequence of checked signed operations represents arbitrary arithmetic
trees with common subexpressions. Count operands select a loop by depth.
Other references index parameters followed by earlier signed results.
The final six indices select independent endpoint expressions. -/
namespace Makoto.S1.SignedTree
open SignedSlice (Bounds)
open SplitMix (Values)

inductive Op where
  | count (loop : Nat)
  | add (x y : Nat)
  | sub (x y : Nat)
  | mul (x y : Nat)
  | div (x y : Nat)
  | rem (x y : Nat)

def Op.Good (d m : Nat) : Op → Prop
  | .count i => i < d
  | .add x y | .sub x y | .mul x y | .div x y | .rem x y => x < m ∧ y < m

instance (d m : Nat) (o : Op) : Decidable (o.Good d m) := by
  cases o <;> simp only [Op.Good] <;> infer_instance

def Ordered (d : Nat) : Nat → List Op → Prop
  | _,[] => True
  | m,o::xs => o.Good d m ∧ Ordered d (m+1) xs

instance decideOrdered (d m : Nat) : (xs : List Op) → Decidable (Ordered d m xs)
  | [] => isTrue True.intro
  | _::xs =>
    letI := decideOrdered d (m+1) xs
    by rw [Ordered]; infer_instance

structure Ends where
  a : Nat
  b : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat

def Ends.slot (v : Ends) : Nat → Nat
  | 0 => v.a
  | 1 => v.b
  | 2 => v.d
  | 3 => v.e
  | 4 => v.f
  | _ => v.g

def Ends.read (v : Ends) (h : Nat → Int) : Values :=
  ⟨h v.a,h v.b,h v.d,h v.e,h v.f,h v.g⟩

structure Shape where
  n0 : Nat
  n1 : Nat
  n2 : Nat
  u : Nat
  v : Nat
  loops : List Bool
  factors : List Bounds
  ops : List Op
  ends : Ends

def Shape.sizes (q : Shape) := [q.n0,q.n1,q.n2]
def Shape.base (q : Shape) := 6+q.factors.length
def Shape.start (q : Shape) := q.base+3*q.loops.length
def Shape.first (q : Shape) := q.start+q.ops.length
def Shape.dst (q : Shape) := q.first+6
def Shape.site (q : Shape) := 5*q.loops.length+q.ops.length+6

def Shape.Bounded (q : Shape) :=
  q.n0 ≤ 65535 ∧ q.n1 ≤ 65535 ∧ q.n2 ≤ 65535 ∧ q.u < 2^64 ∧ q.v < 2^64 ∧
  (∀ b ∈ q.factors, b.Ordered) ∧ Ordered q.loops.length q.factors.length q.ops ∧
  (∀ i ∈ List.range 6, q.ends.slot i < q.factors.length+q.ops.length)

instance (q : Shape) : Decidable q.Bounded := by
  unfold Shape.Bounded Bounds.Ordered
  infer_instance

def Shape.Input (q : Shape) (c : Nat → Int) :=
  ∀ i (h : i < q.factors.length), q.factors[i].Has (c i)

def seed (second : Bool) (i j : Nat) := if second then j else i
def Shape.Counts (q : Shape) (ns : Nat → Nat) :=
  ∀ i (h : i < q.loops.length), ns i < seed q.loops[i] q.u q.v

def Op.value (ns : Nat → Nat) (h : Nat → Int) : Op → Int
  | .count i => ns i
  | .add x y => h x + h y
  | .sub x y => h x - h y
  | .mul x y => h x * h y
  | .div x y => (h x).tdiv (h y)
  | .rem x y => (h x).tmod (h y)

def Divisor (x y : Int) := y ≠ 0 ∧ ¬ (x = -9223372036854775808 ∧ y = -1)

def Op.Domain (h : Nat → Int) : Op → Prop
  | .div x y | .rem x y => Divisor (h x) (h y)
  | _ => True

instance (h : Nat → Int) (o : Op) : Decidable (o.Domain h) := by
  cases o <;> simp only [Op.Domain, Divisor] <;> infer_instance

def advance (ns : Nat → Nat) (h : Nat → Int) (m : Nat) (o : Op) (i : Nat) :=
  if i = m then o.value ns h else h i

def eval (ns : Nat → Nat) : (Nat → Int) → Nat → List Op → Nat → Int
  | h,_,[] => h
  | h,m,o::xs => eval ns (advance ns h m o) (m+1) xs

def Checked (ns : Nat → Nat) : (Nat → Int) → Nat → List Op → Prop
  | _,_,[] => True
  | h,m,o::xs => (o.Domain h ∧ SignedScale.Word (o.value ns h)) ∧
      Checked ns (advance ns h m o) (m+1) xs

def Shape.results (q : Shape) (ns : Nat → Nat) (c : Nat → Int) :=
  eval ns c q.factors.length q.ops

def Shape.values (q : Shape) (ns : Nat → Nat) (c : Nat → Int) : Values :=
  q.ends.read (q.results ns c)

def Shape.Casts (q : Shape) (h : Nat → Int) :=
  ∀ i ∈ List.range 6, Projection.Word 64 (h (q.ends.slot i))

def Shape.Safe (q : Shape) :=
  ∀ ns c, q.Counts ns → q.Input c →
    Checked ns c q.factors.length q.ops ∧ q.Casts (q.results ns c) ∧
    (q.values ns c).call.Bounded 3 ∧ (q.values ns c).call.Fits q.sizes 0

def Shape.plan (q : Shape) : Mixed.Plan :=
  ⟨5,none,[(3,.move (q.dst+1))],
    [⟨0,⟨0,[.range (q.dst+2) (q.dst+3)]⟩,true,true⟩,
     ⟨1,⟨1,[.range (q.dst+4) (q.dst+5)]⟩,false,true⟩,
     ⟨2,⟨2,[.range (q.dst+6) (q.dst+7)]⟩,true,true⟩],[]⟩
def Shape.plans (q : Shape) := [(q.site,Forest.allocPlan 3 q.dst),(q.site+5,q.plan)]
def Connected (q : Shape) (p : Schema.Program) :=
  (Forest.callSites p).map (fun s => (s.site,Forest.binding p s)) =
    q.plans.map (fun c => (c.1,some c.2))

def Args (q : Shape) (s : Frame) (c : Nat → Int) :=
  ∀ i < q.factors.length, s (6+i) = some (.num .i64 (c i))

def Counters (q : Shape) (s : Frame) (ns : Nat → Nat) :=
  ∀ i < q.loops.length, s (q.base+3*i) = some (.num .usize (ns i))

def Slots (q : Shape) (s : Frame) (p : Values) :=
  s q.first = some (.num .usize p.a.toNat) ∧ s (q.first+1) = some (.num .usize p.b.toNat) ∧
  s (q.first+2) = some (.num .usize p.d.toNat) ∧ s (q.first+3) = some (.num .usize p.e.toNat) ∧
  s (q.first+4) = some (.num .usize p.f.toNat) ∧ s (q.first+5) = some (.num .usize p.g.toNat)

end Makoto.S1.SignedTree
