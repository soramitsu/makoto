import ProjectionDecode
import ProjectionPrint

/-! Regenerate the complete ordered rules-2 inventories for the two
decoded families, including quantifiers, checked offsets, version
equations and the single writeback to the enclosing root. -/
namespace Makoto.S1.Projection

def Fields.Safe (f : Fields) := f.x = f.a ∧ f.y = f.b ∧ f.a = f.left ∧ f.b = f.right

def Ranges.Safe (r : Ranges) :=
  r.i = 0 ∧ r.j = 0 ∧ r.lo₁ < r.hi₁ ∧ r.hi₁ ≤ r.n ∧ r.lo₂ < r.hi₂ ∧ r.hi₂ ≤ r.n ∧
  (r.hi₁ ≤ r.lo₂ ∨ r.hi₂ ≤ r.lo₁) ∧ r.n = r.size

def Shape.Safe : Shape → Prop
  | .fields f => f.Safe
  | .ranges r => r.Safe

instance (s : Shape) : Decidable s.Safe := by
  cases s <;> simp only [Shape.Safe,Fields.Safe,Ranges.Safe] <;> infer_instance

def row (fn : String) (site : Nat) (kind : String) (j : Nat) (bs : List Decl)
    (hs : List (E .prop)) (q : E .prop) : Row :=
  ⟨"main::" ++ fn ++ "#s" ++ toString site ++ "." ++ kind ++ "." ++ toString j,kind,bs,hs,q⟩

def word (bits : Nat) (x : E .int) : E .prop :=
  .and (.le (.num 0) x) (.le x (.num (2^bits-1)))

def Fields.goals (f : Fields) : List Row :=
  let putVars := [("x0_a",Kind.int),("x0_b",.int),("x1_a",.int),("x1_b",.int)]
  let putFacts := [word 32 (.iv 0), word 32 (.iv 1),
    .eq (.iv 2) (.num f.x), word 32 (.iv 2), .eq (.iv 3) (.num f.y), word 32 (.iv 3)]
  let fillVars := [("x0_p",Kind.pair),("cw0_0",.int),("cw0_1",.int),("x1_p",.pair)]
  let fields := E.and (word 32 (.field (.pv 0) false)) (word 32 (.field (.pv 0) true))
  let fillFacts := [fields,word 32 (.iv 1),word 32 (.iv 2),
    .eq (.iv 1) (.num f.a),.eq (.iv 2) (.num f.b),
    .pairEq (.pv 3) (.put (.put (.pv 0) false (.iv 1)) true (.iv 2))]
  [row "put" 2 "postcondition" 1 putVars putFacts (.eq (.iv 2) (.num f.a)),
   row "put" 2 "postcondition" 2 putVars putFacts (.eq (.iv 3) (.num f.b)),
   row "fill" 1 "postcondition" 1 fillVars fillFacts (.eq (.field (.pv 3) false) (.num f.left)),
   row "fill" 1 "postcondition" 2 fillVars fillFacts (.eq (.field (.pv 3) true) (.num f.right))]

def elements (a : E .bytes) (n : E .int) : E .prop :=
  .every (.imp (.le (.num 0) .bound) (.imp (.lt .bound n) (word 8 (.get a .bound))))

def sliceWF (a : E .bytes) : E .prop :=
  .and (.le (.num 0) (.len a))
    (.and (.le (.len a) (.num (2^64-1))) (elements a (.len a)))

def arrayWF (n : Nat) : E .prop :=
  .and (.eq (.len (.bv 0)) (.num n)) (elements (.bv 0) (.num n))

def ends (k lo hi : Nat) : List (E .prop) :=
  [.eq (.iv k) (.num lo),word 64 (.iv k),.eq (.iv (k+1)) (.num hi),word 64 (.iv (k+1)),
   .le (.iv k) (.iv (k+1)),.le (.iv (k+1)) (.len (.bv 0))]

def separate : E .prop :=
  .or (.eq (.iv 1) (.iv 2)) (.or (.eq (.iv 3) (.iv 4))
    (.or (.le (.iv 2) (.iv 3)) (.le (.iv 4) (.iv 1))))

def window (k : Nat) : E .bytes := .slice (.bv 0) (.iv k) (.iv (k+1))

def Ranges.goals (r : Ranges) : List Row :=
  let putVars := [("x0_a",Kind.bytes),("x0_b",.bytes)]
  let start := [sliceWF (.bv 0),sliceWF (.bv 1),
    .gt (.len (.bv 0)) (.num 0),.gt (.len (.bv 1)) (.num 0)]
  let stored := start ++ [.eq (.iv 2) (.num r.i),word 64 (.iv 2),.lt (.iv 2) (.len (.bv 0)),
    .bytesEq (.bv 3) (.update (.bv 0) (.iv 2) (.num r.x)),sliceWF (.bv 3)]
  let root := [("x0_p",Kind.bytes)]
  let first := root ++ [("t0_0",.int),("t1_0",.int)]
  let slots := first ++ [("t2_0",.int),("t3_0",.int)]
  let result := slots ++ [("cw2_0",.bytes),("cw2_1",.bytes),("x1_p",.bytes)]
  let initial := [arrayWF r.n]
  let after := initial ++ ends 1 r.lo₁ r.hi₁
  let ready := after ++ ends 3 r.lo₂ r.hi₂
  let write := E.splice (.splice (.bv 0) (.iv 1) (.iv 2) (.bv 5)) (.iv 3) (.iv 4) (.bv 6)
  let final := ready ++ [sliceWF (.bv 5),.eq (.len (.bv 5)) (.len (window 1)),
    sliceWF (.bv 6),.eq (.len (.bv 6)) (.len (window 3)),
    .eq (.len (.bv 5)) (.sub (.iv 2) (.iv 1)),
    .eq (.len (.bv 6)) (.sub (.iv 4) (.iv 3)),.bytesEq (.bv 7) write]
  [row "put" 0 "bounds" 1 putVars start (.lt (.num r.i) (.len (.bv 0))),
   row "put" 2 "bounds" 1 (putVars ++ [("t0_0",.int),("x1_a",.bytes)]) stored
    (.lt (.num r.j) (.len (.bv 1))),
   row "fill" 0 "bounds" 1 root initial (.le (.num r.lo₁) (.num r.hi₁)),
   row "fill" 0 "bounds" 2 root initial (.le (.num r.hi₁) (.len (.bv 0))),
   row "fill" 1 "bounds" 1 first after (.le (.num r.lo₂) (.num r.hi₂)),
   row "fill" 1 "bounds" 2 first after (.le (.num r.hi₂) (.len (.bv 0))),
   row "fill" 2 "disjoint" 1 slots ready separate,
   row "fill" 2 "precondition" 1 slots ready (.gt (.len (window 1)) (.num 0)),
   row "fill" 2 "precondition" 2 slots ready (.gt (.len (window 3)) (.num 0)),
   row "fill" 3 "postcondition" 1 result final (.eq (.len (.bv 7)) (.num r.size))]

def Shape.goals : Shape → List Row
  | .fields f => f.goals
  | .ranges r => r.goals

structure Matches (s : Shape) (v : Inventory) : Prop where
  raw : s.goals = v.rows
  printed : v.checked = true

end Makoto.S1.Projection
