import DynamicSyntax
import MixedArgs

/-! Every site supplies three checked slices of distinct roots and a
fresh box. A later site may exchange any of the three roles. -/
namespace Makoto.S1.Chain

structure Call where
  a : Nat
  b : Nat
  c : Nat
  hiA : Nat
  hiB : Nat
  hiC : Nat
  deriving DecidableEq

def Call.Ordered (g : Call) :=
  g.a < 3 ∧ g.b < 3 ∧ g.c < 3 ∧ g.a ≠ g.b ∧ g.a ≠ g.c ∧ g.b ≠ g.c

def Call.Bounded (g : Call) :=
  g.Ordered ∧ g.hiA < 2^64 ∧ g.hiB < 2^64 ∧ g.hiC < 2^64

def Call.Fits (g : Call) (sizes : Nat → Nat) (limit : Nat) :=
  (limit ≤ g.hiA ∧ g.hiA ≤ sizes g.a) ∧ (limit ≤ g.hiB ∧ g.hiB ≤ sizes g.b) ∧
    (limit ≤ g.hiC ∧ g.hiC ≤ sizes g.c)

instance (g : Call) : Decidable g.Ordered := by unfold Call.Ordered; infer_instance
instance (g : Call) : Decidable g.Bounded := by unfold Call.Bounded; infer_instance
instance (g : Call) (sizes : Nat → Nat) (k : Nat) : Decidable (g.Fits sizes k) := by
  unfold Call.Fits; infer_instance

def Call.plan (g : Call) (dst : Nat) : Mixed.Plan :=
  ⟨5,none,[(3,.move (dst+1))],
    [⟨0,⟨g.a,[.range (dst+2) (dst+3)]⟩,true,true⟩,
     ⟨1,⟨g.b,[.range (dst+4) (dst+5)]⟩,false,true⟩,
     ⟨2,⟨g.c,[.range (dst+6) (dst+7)]⟩,true,true⟩],[]⟩

def recPlan : Mixed.Plan :=
  ⟨6,none,[(3,.copy 6),(4,.copy 4)],
    [⟨0,⟨0,[]⟩,true,false⟩,⟨1,⟨1,[]⟩,true,false⟩,⟨2,⟨2,[]⟩,true,false⟩],[]⟩

structure Shape where
  n : Nat
  m : Nat
  r : Nat
  form : Dynamic.Form
  calls : List Call
  sizeP : Nat
  sizeQ : Nat
  sizeR : Nat
  deriving DecidableEq

def triple (a b c : Nat) : Nat → Nat
  | 0 => a
  | 1 => b
  | _ => c

def Shape.sizes (q : Shape) := triple q.n q.m q.r

-- All three roots participate in the outer mutable join or loop cut.
def covers (xs : List Call) : Bool :=
  [0,1,2].all fun i => xs.any fun g => g.a == i || g.c == i

def Shape.limit (q : Shape) : Nat :=
  match q.form with
  | .branch l | .recur l _ => l
  | .loop _ v _ => v

def Shape.Bounded (q : Shape) :=
  q.n ≤ 65535 ∧ q.m ≤ 65535 ∧ q.r ≤ 65535 ∧ q.form.Bounded ∧
    q.calls ≠ [] ∧ ∀ g ∈ q.calls, g.Bounded

def Shape.Safe (q : Shape) :=
  q.sizeP = q.n ∧ q.sizeQ = q.m ∧ q.sizeR = q.r ∧
    (∀ g ∈ q.calls, g.Fits q.sizes q.limit) ∧
    (match q.form with
    | .branch _ => True
    | .loop l v d => l ≤ v ∧ d = 1
    | .recur _ d => d = 1)

instance (q : Shape) : Decidable q.Bounded := by unfold Shape.Bounded; infer_instance
instance (q : Shape) : Decidable q.Safe := by unfold Shape.Safe; split <;> infer_instance

end Makoto.S1.Chain
