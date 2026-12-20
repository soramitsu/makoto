import DynamicSyntax
import MixedArgs

/-! Two independently sized array roots. Each call copies the selected
second cell into the first and writes the byte into the second. A guard
can enclose a sequence of further calls and guards. -/
namespace Makoto.S1.Multi

inductive Code where
  | done
  | call (rev : Bool) (fixed : Option Nat) (more : Code)
  | guard (cap : Nat) (yes more : Code)
  deriving DecidableEq

def Code.temps : Code → Nat
  | .done => 0
  | .call _ _ more => 2 + more.temps
  | .guard _ yes more => 1 + yes.temps + more.temps

def Code.sites : Code → Nat
  | .done => 0
  | .call _ _ more => 3 + more.sites
  | .guard _ yes more => 2 + yes.sites + more.sites

def Code.bounded : Code → Bool
  | .done => true
  | .call _ fixed more => decide (fixed.getD 0 < 2^64) && more.bounded
  | .guard cap yes more => (decide (0 < cap ∧ cap < 2^64) && decide (yes ≠ .done)) &&
      yes.bounded && more.bounded

def Code.fits (n m : Nat) : Code → Bool
  | .done => true
  | .call rev fixed more =>
    (match fixed with
    | none => true
    | some z => decide (z < if rev then m else n)) && more.fits n m
  | .guard _ yes more => yes.fits n m && more.fits n m

structure Shape where
  n : Nat
  m : Nat
  form : Dynamic.Form
  tail : Code
  sizeP : Nat
  sizeQ : Nat
  deriving DecidableEq

def Shape.code (q : Shape) := Code.call false none q.tail
def Shape.Bounded (q : Shape) :=
  q.n ≤ 65535 ∧ q.m ≤ 65535 ∧ q.form.Bounded ∧ q.code.bounded = true

def Shape.Safe (q : Shape) :=
  q.sizeP = q.n ∧ q.sizeQ = q.m ∧ q.code.fits q.n q.m = true ∧
    (match q.form with
    | .branch l => l ≤ q.n ∧ l ≤ q.m
    | .loop l v d => l ≤ v ∧ v ≤ q.n ∧ v ≤ q.m ∧ d = 1
    | .recur l d => l ≤ q.n ∧ l ≤ q.m ∧ d = 1)

instance (q : Shape) : Decidable q.Bounded := by unfold Shape.Bounded; infer_instance
instance (q : Shape) : Decidable q.Safe := by unfold Shape.Safe; split <;> infer_instance

def putPlan (rev : Bool) (dst : Nat) : Mixed.Plan :=
  ⟨5,none,[(2,.copy 3)],
    [⟨0,⟨if rev then 1 else 0,[.index dst]⟩,true,false⟩,
     ⟨1,⟨if rev then 0 else 1,[.index (dst+1)]⟩,true,false⟩],[]⟩

def recPlan : Mixed.Plan :=
  ⟨6,none,[(2,.copy 5),(3,.copy 3)],[⟨0,⟨0,[]⟩,true,false⟩,⟨1,⟨1,[]⟩,true,false⟩],[]⟩

end Makoto.S1.Multi
