import DualSliceSyntax
import SignedSliceGoals

/-! The second multiply uses two fresh inputs, after the first sum.
The row contexts below include only computations already checked. -/
namespace Makoto.S1.DualSlice
open Projection
open SignedSlice (root bounds product position bind castTo signed spec boundRead)

-- The helper has no endpoint parameters and its three obligations are
-- exactly the same as for a width-based caller.
def Shape.single (q : Shape) : SignedSlice.Shape :=
  ⟨q.n,q.value,q.expect,q.start,q.step,q.delta,q.finish⟩

theorem Shape.single_bounded {q : Shape} (b : q.Bounded) : q.single.Bounded :=
  ⟨b.1,b.2.1,b.2.2.1,b.2.2.2.1,b.2.2.2.2.1,b.2.2.2.2.2.1,b.2.2.2.2.2.2.1⟩

def inputs : List Decl := root ++
  [("x0_start",.int),("x0_step",.int),("x0_delta",.int),("x0_finish",.int),
   ("x0_stride",.int),("x0_shift",.int)]

def lower : E .int := .add (.iv 1) (.iv 7)
def extent : E .int := .mul (.iv 5) (.iv 6)
def upper : E .int := .add (.iv 4) (.iv 9)

def Shape.entry (q : Shape) :=
  [arrayWF q.n,signed (.iv 1),signed (.iv 2),signed (.iv 3),signed (.iv 4),
    signed (.iv 5),signed (.iv 6)] ++
  bounds q.start 1 ++ bounds q.step 2 ++ bounds q.delta 3 ++
  bounds q.finish 4 ++ bounds q.stride 5 ++ bounds q.shift 6

def Shape.scaled (q : Shape) := q.entry ++ bind 7 product
def Shape.low (q : Shape) := q.scaled ++ bind 8 lower
def Shape.extended (q : Shape) := q.low ++ bind 9 extent
def Shape.high (q : Shape) := q.extended ++ bind 10 upper
def Shape.first (q : Shape) := q.high ++ castTo 11 8
def Shape.both (q : Shape) := q.first ++ castTo 12 10
def preRange := castTo 13 11 ++ castTo 14 12 ++
  [E.le (.iv 13) (.iv 14),.le (.iv 14) (.len (.bv 0))]
def Shape.ready (q : Shape) := q.both ++ preRange

def Shape.write (q : Shape) := q.ready ++
  [sliceWF (.bv 15),.eq (.len (.bv 15)) (.len (window 13)),
   .eq (.len (.bv 15)) (.sub (.iv 14) (.iv 13)),.eq (.get (.bv 15) (.num 0)) (.num q.expect),
   .bytesEq (.bv 16) (.splice (.bv 0) (.iv 13) (.iv 14) (.bv 15))]

def Shape.defined (q : Shape) := q.entry ++
  [E.and (.eq (.len (.bv 7)) (.num q.n)) (elements (.bv 7) (.num q.n)),
   .eq (.len (.bv 7)) (.num q.n)]

def Shape.goals (q : Shape) : List Row :=
  let m := inputs ++ [("x0_offset",.int)]
  let l := m ++ [("x0_lo",.int)]
  let e := l ++ [("x0_span",.int)]
  let h := e ++ [("x0_hi",.int)]
  let a := h ++ [("x0_a",.int)]
  let b := a ++ [("x0_b",.int)]
  let c := b ++ [("t0_0",.int),("t1_0",.int)]
  let out := c ++ [("cw7_0",.bytes),("x1_p",.bytes)]
  q.single.helper ++
  [spec "fill" (inputs ++ [("x1_p",.bytes)]) q.defined (boundRead position 7),
   row "fill" 0 "overflow" 1 inputs q.entry (signed product),
   row "fill" 1 "overflow" 1 m q.scaled (signed lower),
   row "fill" 2 "overflow" 1 l q.low (signed extent),
   row "fill" 3 "overflow" 1 e q.extended (signed upper),
   row "fill" 4 "overflow" 1 h q.high (word 64 (.iv 8)),
   row "fill" 5 "overflow" 1 a q.first (word 64 (.iv 10)),
   row "fill" 6 "bounds" 1 b q.both (.le (.iv 11) (.iv 12)),
   row "fill" 6 "bounds" 2 b q.both (.le (.iv 12) (.len (.bv 0))),
   row "fill" 7 "precondition" 1 c q.ready (.gt (.len (window 13)) (.num 0)),
   row "fill" 8 "postcondition" 1 out q.write (.eq (.len (.bv 16)) (.num q.n)),
   row "fill" 8 "postcondition" 2 out q.write (.eq (.get (.bv 16) position) (.num q.expect))]

structure Matches (q : Shape) (v : Inventory) : Prop where
  raw : q.goals = v.rows
  printed : v.checked true = true

end Makoto.S1.DualSlice
