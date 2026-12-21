import SignedSliceSyntax
import ProjectionGoals

/-! Fourteen rules-2 rows. Every arithmetic result and checked conversion
enters the context only after the goal which establishes its range.
The helper result is a fresh, length-preserving slice. -/
namespace Makoto.S1.SignedSlice
open Projection

def literal : Int → E .int
  | .ofNat n => .num n
  | .negSucc n => .negSucc n

def signed (e : E .int) : E .prop :=
  .and (.le (literal (-9223372036854775808)) e) (.le e (.num 9223372036854775807))

def spec (fn : String) (bs : List Decl) (hs : List (E .prop)) (claim : E .prop) : Row :=
  ⟨"main::" ++ fn ++ "#d.spec_wf.1","spec_wf",bs,hs,claim⟩

def boundRead (i : E .int) (src : Nat) : E .prop :=
  .and (.le (.num 0) i) (.lt i (.len (.bv src)))

def root : List Decl := [("x0_p",.bytes)]
def putFacts : List (E .prop) := [sliceWF (.bv 0),.gt (.len (.bv 0)) (.num 0)]

def Shape.helper (q : Shape) : List Row :=
  let safe := putFacts ++ [sliceWF (.bv 1),.eq (.len (.bv 1)) (.len (.bv 0))]
  let update := putFacts ++ [.eq (.iv 1) (.num 0),word 64 (.iv 1),.lt (.iv 1) (.len (.bv 0)),
    .bytesEq (.bv 2) (.update (.bv 0) (.iv 1) (.num q.value)),sliceWF (.bv 2)]
  [spec "put" (root ++ [("x1_p",.bytes)]) safe (boundRead (.num 0) 1),
   row "put" 0 "bounds" 1 root putFacts (.lt (.num 0) (.len (.bv 0))),
   row "put" 2 "postcondition" 1 (root ++ [("t0_0",.int),("x1_p",.bytes)]) update
     (.eq (.get (.bv 2) (.num 0)) (.num q.expect))]

def inputs : List Decl := root ++
  [("x0_start",.int),("x0_step",.int),("x0_delta",.int),("x0_width",.int)]

def bounds (b : Bounds) (i : Nat) : List (E .prop) :=
  [.le (literal b.lo) (.iv i),.le (.iv i) (literal b.hi)]

def product : E .int := .mul (.iv 2) (.iv 3)
def position : E .int := .add (.iv 1) product
def lower : E .int := .add (.iv 1) (.iv 5)
def upper : E .int := .add (.iv 6) (.iv 4)
def bind (i : Nat) (e : E .int) : List (E .prop) := [.eq (.iv i) e,signed (.iv i)]
def castTo (i j : Nat) : List (E .prop) := [.eq (.iv i) (.iv j),word 64 (.iv i)]

def Shape.entry (q : Shape) :=
  [arrayWF q.n,signed (.iv 1),signed (.iv 2),signed (.iv 3),signed (.iv 4)] ++
  bounds q.start 1 ++ bounds q.step 2 ++ bounds q.delta 3 ++ bounds q.width 4

def Shape.scaled (q : Shape) := q.entry ++ bind 5 product
def Shape.low (q : Shape) := q.scaled ++ bind 6 lower
def Shape.high (q : Shape) := q.low ++ bind 7 upper
def Shape.first (q : Shape) := q.high ++ castTo 8 6
def Shape.both (q : Shape) := q.first ++ castTo 9 7
def preRange := castTo 10 8 ++ castTo 11 9 ++
  [E.le (.iv 10) (.iv 11),.le (.iv 11) (.len (.bv 0))]
def Shape.ready (q : Shape) := q.both ++ preRange

def Shape.write (q : Shape) := q.ready ++
  [sliceWF (.bv 12),.eq (.len (.bv 12)) (.len (window 10)),
   .eq (.len (.bv 12)) (.sub (.iv 11) (.iv 10)),.eq (.get (.bv 12) (.num 0)) (.num q.expect),
   .bytesEq (.bv 13) (.splice (.bv 0) (.iv 10) (.iv 11) (.bv 12))]

def Shape.goals (q : Shape) : List Row :=
  let m := inputs ++ [("x0_offset",.int)]
  let l := m ++ [("x0_lo",.int)]
  let h := l ++ [("x0_hi",.int)]
  let a := h ++ [("x0_a",.int)]
  let b := a ++ [("x0_b",.int)]
  let c := b ++ [("t0_0",.int),("t1_0",.int)]
  let out := c ++ [("cw6_0",.bytes),("x1_p",.bytes)]
  let result := E.and (.eq (.len (.bv 5)) (.num q.n)) (elements (.bv 5) (.num q.n))
  let defined := q.entry ++ [result,.eq (.len (.bv 5)) (.num q.n)]
  q.helper ++
  [spec "fill" (inputs ++ [("x1_p",.bytes)]) defined (boundRead position 5),
   row "fill" 0 "overflow" 1 inputs q.entry (signed product),
   row "fill" 1 "overflow" 1 m q.scaled (signed lower),
   row "fill" 2 "overflow" 1 l q.low (signed upper),
   row "fill" 3 "overflow" 1 h q.high (word 64 (.iv 6)),
   row "fill" 4 "overflow" 1 a q.first (word 64 (.iv 7)),
   row "fill" 5 "bounds" 1 b q.both (.le (.iv 8) (.iv 9)),
   row "fill" 5 "bounds" 2 b q.both (.le (.iv 9) (.len (.bv 0))),
   row "fill" 6 "precondition" 1 c q.ready (.gt (.len (window 10)) (.num 0)),
   row "fill" 7 "postcondition" 1 out q.write (.eq (.len (.bv 13)) (.num q.n)),
   row "fill" 7 "postcondition" 2 out q.write (.eq (.get (.bv 13) position) (.num q.expect))]

structure Matches (q : Shape) (v : Inventory) : Prop where
  raw : q.goals = v.rows
  printed : v.checked true = true

theorem literals :
    (literal (-2)).scoped [] false = false ∧
    (literal (-2)).scoped [] false true = true ∧
    (literal (-2)).render [] false = "(-2 : Int)" := by decide +kernel

theorem matches_unique {q : Shape} {v w : Inventory} (a : Matches q v) (b : Matches q w) :
    v = w := by
  have h := a.printed
  have k := b.printed
  simp only [Inventory.checked,Bool.and_eq_true,beq_iff_eq] at h k
  have eq := a.raw.symm.trans b.raw
  cases v
  cases w
  exact Inventory.mk.injEq .. |>.mpr ⟨h.1.1.1.trans k.1.1.1.symm,eq,
    h.2.trans ((congrArg (List.map Row.lines) eq).trans k.2.symm)⟩

end Makoto.S1.SignedSlice
