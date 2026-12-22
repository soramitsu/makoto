import SplitMixSyntax
import GridGoals
import SignedSliceGoals

/-! Six separate cast rows precede the two loop cuts. The counter sum
is checked inside the inner loop before allocation. Each endpoint has
its own checked addition and alias in the successful arm. -/
namespace Makoto.S1.SplitMix
open Projection
open Cross (Vars Facts array asNum less rank dec required)
open SignedSlice (bounds signed castTo)
open Grid (down counter)
open ArrayCall (temp)
open Forest (version)

def inputs : Vars :=
  [("x0_p0",.bytes),("x0_p1",.bytes),("x0_p2",.bytes),("x0_i",.int),("x0_x",.int),
   ("x0_j",.int),("x0_a",.int),("x0_b",.int),("x0_d",.int),("x0_e",.int),("x0_f",.int),("x0_g",.int)]

def Shape.entry (q : Shape) : Facts :=
  [array 0 q.n0,array 1 q.n1,array 2 q.n2,word 64 (.iv 3),word 8 (.iv 4),word 64 (.iv 5),
   signed (.iv 6),signed (.iv 7),signed (.iv 8),signed (.iv 9),signed (.iv 10),signed (.iv 11),
   less 3 q.u,less 5 q.v] ++ bounds q.a 6 ++ bounds q.b 7 ++ bounds q.d 8 ++
  bounds q.e 9 ++ bounds q.f 10 ++ bounds q.g 11

def aliases : Vars :=
  [("x0_aa",.int),("x0_bb",.int),("x0_dd",.int),("x0_ee",.int),("x0_ff",.int),("x0_gg",.int)]

def Shape.casts (q : Shape) : Nat → Facts
  | 0 => q.entry
  | i+1 => q.casts i ++ castTo (12+i) (6+i)

def Shape.conversions (q : Shape) : List Row :=
  (List.range 6).map fun i => row "fill" i "overflow" 1 (inputs ++ aliases.take i)
    (q.casts i) (word 64 (.iv (6+i)))

def initVars : Vars := inputs ++ aliases ++ [("x0_n",.int)]
def outerVars : Vars := initVars ++ [version 0 1,version 2 1,("x1_n",.int),("t0_0",.flag)]
def middleVars : Vars := outerVars ++ [temp 1,("x2_n",.int),("x0_m",.int)]
def innerVars : Vars := middleVars ++ [version 0 2,version 2 2,("x1_m",.int),("t2_0",.flag)]
def bodyVars : Vars := innerVars ++ [temp 3,("x2_m",.int)]
def callVars : Vars := bodyVars ++ [("x0_k",.int)]

def Shape.setup (q : Shape) := q.casts 6 ++ asNum 18 (.iv 3)
def Shape.outer (q : Shape) :=
  q.setup ++ [array 19 q.n0,array 20 q.n2] ++ counter 21 q.u true
def Shape.middle (q : Shape) := q.outer ++ down 21 ++ asNum 25 (.iv 5)
def Shape.inner (q : Shape) (b : Bool) :=
  q.middle ++ [array 26 q.n0,array 27 q.n2] ++ counter 28 q.v b
def Shape.body (q : Shape) := q.inner true ++ down 28
def sum : E .int := .add (.iv 24) (.iv 31)
def Shape.attempt (q : Shape) := q.body ++ asNum 32 sum

def cursor : Forest.Cursor :=
  ⟨fun r => if r = 0 then 26 else if r = 2 then 27 else r,
   fun r => if r = 1 then 0 else 2,33,17,4,0⟩

def endpoint (i : Nat) : E .int := .add (.iv 32) (.iv i)
def argFacts (r u i : Nat) :=
  asNum u (endpoint i) ++ asNum (u+1) (endpoint (i+1)) ++
  Cross.bounds r (u+2) (.iv u) (.iv (u+1))

def argRows (r u i temp site : Nat) (hs : Facts) : List Row :=
  let vs := callVars ++ cursor.names temp
  let v := vs ++ [ArrayCall.temp (temp+5)]
  let w := v ++ [ArrayCall.temp (temp+6)]
  let h := hs ++ asNum u (endpoint i)
  let h' := h ++ asNum (u+1) (endpoint (i+1))
  [row "fill" site "overflow" 1 vs hs (word 64 (endpoint i)),
   row "fill" (site+1) "overflow" 1 v h (word 64 (endpoint (i+1))),
   row "fill" (site+2) "bounds" 1 w h' (.le (.iv u) (.iv (u+1))),
   row "fill" (site+2) "bounds" 2 w h' (.le (.iv (u+1)) (.len (.bv r)))]

def Shape.granted (q : Shape) := q.attempt ++ cursor.grant 3
def Shape.ready (q : Shape) :=
  q.granted ++ argFacts 26 36 12 ++ argFacts 1 40 14 ++ argFacts 27 44 16

def Shape.preconditions (q : Shape) : List Row :=
  let vs := callVars ++ cursor.names 12
  [row "fill" 28 "precondition" 1 vs q.ready (required 26 38),
   row "fill" 28 "precondition" 2 vs q.ready (required 1 42),
   row "fill" 28 "precondition" 3 vs q.ready (required 27 46)]

def returned : Facts :=
  let y := Cross.someTest 34 true
  let z := Cross.someTest 34 false
  let restore := cursor.restore (Values.call ⟨0,0,0,0,0,0⟩)
  cursor.alloc 3 ++ Chain.edges y z (Cross.unpack 33 ++ argFacts 26 36 12 ++
    argFacts 1 40 14 ++ argFacts 27 44 16 ++ restore) ++
    Chain.chooseRoot y z 26 50 52 ++ Chain.chooseRoot y z 27 51 53

def Shape.control (q : Shape) : List Row :=
  let vs := callVars ++ cursor.names 12 ++ Multi.replies 28 .bytes ++
    [version 0 3,version 2 3,version 0 4,version 2 4]
  let hs := q.attempt ++ returned
  [row "fill" 7 "invariant_entry" 1 initVars q.setup (less 18 q.u),
   row "fill" 7 "invariant_preserved" 1 innerVars (q.inner false) (less 24 q.u),
   row "fill" 7 "termination" 1 innerVars (q.inner false ++ [less 24 q.u]) (rank 21 24),
   row "fill" 9 "overflow" 1 outerVars q.outer (word 64 (dec 21 1)),
   row "fill" 12 "invariant_entry" 1 middleVars q.middle (less 25 q.v),
   row "fill" 12 "invariant_preserved" 1 vs hs (less 31 q.v),
   row "fill" 12 "termination" 1 vs (hs ++ [less 31 q.v]) (rank 28 31),
   row "fill" 14 "overflow" 1 innerVars (q.inner true) (word 64 (dec 28 1))]

def Shape.goals (q : Shape) : List Row :=
  Chain.helper ++ q.conversions ++ q.control ++ [row "fill" 16 "overflow" 1 bodyVars q.body (word 64 sum)] ++
  argRows 26 36 12 0 19 q.granted ++ argRows 1 40 14 4 22 (q.granted ++ argFacts 26 36 12) ++
  argRows 27 44 16 8 25 (q.granted ++ argFacts 26 36 12 ++ argFacts 1 40 14) ++ q.preconditions

structure Matches (q : Shape) (v : Inventory) : Prop where
  raw : q.goals = v.rows
  printed : v.checked true = true

end Makoto.S1.SplitMix
