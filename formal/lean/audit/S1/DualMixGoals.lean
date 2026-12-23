import DualMixSyntax
import ForestGoals
import SignedSliceGoals

/-! The arithmetic prefix runs before the allocation. Only a grant
reaches the three range checks and helper preconditions. Distinct
range aliases are bound in the order of the three actual operands. -/
namespace Makoto.S1.DualMix
open Projection
open Cross (Vars Facts array asNum add required)
open SignedSlice (signed bounds bind castTo)

def inputs : Vars :=
  [("x0_p0",.bytes),("x0_p1",.bytes),("x0_p2",.bytes),("x0_start",.int),("x0_x",.int),
   ("x0_step",.int),("x0_delta",.int),("x0_finish",.int),("x0_stride",.int),("x0_shift",.int)]

def lowerMul : E .int := .mul (.iv 5) (.iv 6)
def lower : E .int := .add (.iv 3) (.iv 10)
def upperMul : E .int := .mul (.iv 8) (.iv 9)
def upper : E .int := .add (.iv 7) (.iv 12)

def Shape.entry (q : Shape) :=
  [array 0 q.n,array 1 q.n,array 2 q.n,signed (.iv 3),word 8 (.iv 4),signed (.iv 5),
    signed (.iv 6),signed (.iv 7),signed (.iv 8),signed (.iv 9)] ++
  bounds q.start 3 ++ bounds q.step 5 ++ bounds q.delta 6 ++
  bounds q.finish 7 ++ bounds q.stride 8 ++ bounds q.shift 9

def Shape.scaled (q : Shape) := q.entry ++ bind 10 lowerMul
def Shape.low (q : Shape) := q.scaled ++ bind 11 lower
def Shape.extended (q : Shape) := q.low ++ bind 12 upperMul
def Shape.high (q : Shape) := q.extended ++ bind 13 upper
def Shape.first (q : Shape) := q.high ++ castTo 14 11
def Shape.both (q : Shape) := q.first ++ castTo 15 13

def m := inputs ++ [("x0_offset",.int)]
def lo := m ++ [("x0_lo",.int)]
def ext := lo ++ [("x0_span",.int)]
def hi := ext ++ [("x0_hi",.int)]
def one := hi ++ [("x0_a",.int)]
def two := one ++ [("x0_b",.int)]

def Shape.arithmetic (q : Shape) : List Row :=
  [row "fill" 0 "overflow" 1 inputs q.entry (signed lowerMul),
   row "fill" 1 "overflow" 1 m q.scaled (signed lower),
   row "fill" 2 "overflow" 1 lo q.low (signed upperMul),
   row "fill" 3 "overflow" 1 ext q.extended (signed upper),
   row "fill" 4 "overflow" 1 hi q.high (word 64 (.iv 11)),
   row "fill" 5 "overflow" 1 one q.first (word 64 (.iv 13))]

def cursor : Forest.Cursor := ⟨id,fun _ => 0,16,6,0,0⟩

def argFacts (root u : Nat) :=
  asNum u (add 14 0) ++ asNum (u+1) (add 15 0) ++
    Cross.bounds root (u+2) (.iv u) (.iv (u+1))

def argRows (root u temp site : Nat) (hs : Facts) : List Row :=
  let vars := two ++ cursor.names temp
  let v := vars ++ [ArrayCall.temp (temp+1)]
  let w := v ++ [ArrayCall.temp (temp+2)]
  let h := hs ++ asNum u (add 14 0)
  let k := h ++ asNum (u+1) (add 15 0)
  [row "fill" site "overflow" 1 vars hs (word 64 (add 14 0)),
   row "fill" (site+1) "overflow" 1 v h (word 64 (add 15 0)),
   row "fill" (site+2) "bounds" 1 w k (.le (.iv u) (.iv (u+1))),
   row "fill" (site+2) "bounds" 2 w k (.le (.iv (u+1)) (.len (.bv root)))]

def Shape.granted (q : Shape) := q.both ++ cursor.grant 3
def Shape.ready (q : Shape) := q.granted ++ argFacts 0 19 ++ argFacts 1 23 ++ argFacts 2 27

def Shape.preconditions (q : Shape) : List Row :=
  let vars := two ++ cursor.names 12
  [row "fill" 17 "precondition" 1 vars q.ready (required 0 21),
   row "fill" 17 "precondition" 2 vars q.ready (required 1 25),
   row "fill" 17 "precondition" 3 vars q.ready (required 2 29)]

def Shape.goals (q : Shape) : List Row :=
  Chain.helper ++ q.arithmetic ++ argRows 0 19 0 8 q.granted ++
  argRows 1 23 4 11 (q.granted ++ argFacts 0 19) ++
  argRows 2 27 8 14 (q.granted ++ argFacts 0 19 ++ argFacts 1 23) ++ q.preconditions

structure Matches (q : Shape) (v : Inventory) : Prop where
  raw : q.goals = v.rows
  printed : v.checked true = true

end Makoto.S1.DualMix
