import ArraySyntax
import DynamicSyntax
import MixedArgs

/-! Mixed loans on a guarded index or a countdown. The mutable slice
starts at the index and its upper end adds first. The shared slice
starts at the index plus gap and ends at hi. -/
namespace Makoto.S1.Cross

def recPlan : Mixed.Plan :=
  ⟨6,none,[(1,.copy 4),(2,.copy 2)],[⟨0,⟨0,[]⟩,true,false⟩],[]⟩

structure Shape where
  n : Nat
  form : Dynamic.Form
  first : Nat
  gap : Nat
  hi : Nat
  pos : Nat
  size : Nat
  source : ArrayCall.Source
  deriving DecidableEq

def Shape.boxed (q : Shape) : Bool :=
  match q.source with
  | .drop .. | .take .. => true
  | _ => false

-- The first add binds dst. Each add is followed by its two range
-- destinations. A successful allocation binds z immediately before dst.
def Shape.arg (q : Shape) (dst : Nat) : ArrayCall.Shape where
  n := q.n
  inputs := []
  requires := []
  steps := []
  args := [("a",.slice true (dst+1)), ("b",.slice false (dst+4)), ("x",.byte 2)] ++
    if q.boxed then [("z",.box (dst-1))] else []
  needs := [0,1]
  target := 0
  pos := q.pos
  source := q.source

def Shape.dst (q : Shape) : Nat :=
  (match q.form with | .branch .. => 4 | .loop .. => 6 | .recur .. => 5) +
    if q.boxed then 2 else 0

def Shape.callSite (q : Shape) : Nat :=
  (match q.form with | .branch .. => 6 | .loop .. => 9 | .recur .. => 7) +
    if q.boxed then 2 else 0

def Shape.Bounded (q : Shape) :=
  q.n ≤ 65535 ∧ q.form.Bounded ∧ q.first < 2^64 ∧ q.gap < 2^64 ∧ q.hi < 2^64 ∧
  q.pos < 2^64 ∧ (match q.source with
    | .value 2 | .drop 2 3 | .take 3 => True
    | .get 1 i => i < 2^64
    | _ => False)

instance (q : Shape) : Decidable q.Bounded := by
  unfold Shape.Bounded
  split <;> infer_instance

end Makoto.S1.Cross
