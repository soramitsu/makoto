import GridFlow

/-! Each loop cuts the same written arrays but introduces its own
versions. Outer preservation uses the inner exit. Inner preservation
uses both guarded joins. Neither branch sees the other's local facts. -/
namespace Makoto.S1.Grid
open Projection
open Cross (Vars Facts array less test asNum dec rank)
open Forest (Cursor Piece version)
open ArrayCall (temp)

def cutFacts (ns js : List Nat) (base : Nat) : Facts :=
  js.map fun j => array (base + js.idxOf j) (Forest.size ns j)

def counter (r v : Nat) (b : Bool) : Facts :=
  [word 64 (.iv r),less r v,.flagEq (.fv (r+1)) (.flagGt (.iv r) (.num 0)),test (r+1) b]

def down (r : Nat) : Facts := asNum (r+2) (dec r 1) ++ asNum (r+3) (.iv (r+2))

def rootAt (js : List Nat) (base i : Nat) := if i ∈ js then base + js.idxOf i else i

namespace Shape

def outerSlot (q : Shape) := q.sizes.length+4+q.cuts.length
def innerSlot (q : Shape) := q.outerSlot+5+q.cuts.length

def initVars (q : Shape) : Vars :=
  Forest.inputs q.sizes.length ++ [("x0_j",.int),("x0_n",.int)]
def outerVars (q : Shape) : Vars :=
  q.initVars ++ q.cuts.map (fun i => version i 1) ++ [("x1_n",.int),("t0_0",.flag)]
def innerInitVars (q : Shape) : Vars :=
  q.outerVars ++ [temp 1,("x2_n",.int),("x0_k",.int)]
def innerVars (q : Shape) : Vars :=
  q.innerInitVars ++ q.cuts.map (fun i => version i 2) ++ [("x1_k",.int),("t2_0",.flag)]
def bodyVars (q : Shape) : Vars := q.innerVars ++ [temp 3,("x2_k",.int)]
def armVars (q : Shape) : Vars := q.bodyVars ++ [temp 4,temp 5,temp 6,("t7_0",.flag)]

def setup (q : Shape) : Facts :=
  let n := q.sizes.length
  Forest.arrays q.sizes 0 ++ [word 64 (.iv n),word 8 (.iv (n+1)),word 64 (.iv (n+2)),
    less n q.l,less (n+2) q.m] ++ asNum (n+3) (.iv n)

def outside (q : Shape) (b : Bool) : Facts :=
  q.setup ++ cutFacts q.sizes q.cuts (q.sizes.length+4) ++ counter q.outerSlot q.v b

def innerInit (q : Shape) : Facts :=
  q.outside true ++ down q.outerSlot ++ asNum (q.outerSlot+4) (.iv (q.sizes.length+2))

def inside (q : Shape) (b : Bool) : Facts :=
  q.innerInit ++ cutFacts q.sizes q.cuts (q.outerSlot+5) ++ counter q.innerSlot q.w b

def body (q : Shape) := q.inside true ++ down q.innerSlot

def startCursor (q : Shape) : Cursor :=
  ⟨rootAt q.cuts (q.outerSlot+5),fun i => if i ∈ q.cuts then 2 else 0,q.innerSlot+8,15,8,0⟩

def guardSum (q : Shape) := q.index.term (q.outerSlot+3) (q.innerSlot+3)
def guardBound (q : Shape) (u : Nat) : E .prop :=
  .lt (.iv u) (.len (.bv (q.startCursor.root q.root)))

def guardRead (q : Shape) : Facts :=
  let r := q.innerSlot
  asNum (r+4) q.guardSum ++ asNum (r+5) (.iv (r+4)) ++
    [q.guardBound (r+5),.eq (.iv (r+6)) (.get (.bv (q.startCursor.root q.root)) (.iv (r+5))),
     word 8 (.iv (r+6)),Multi.guardFact (r+7) (r+6) q.threshold]

def arm (q : Shape) (b : Bool) := q.body ++ q.guardRead ++ [test (q.innerSlot+7) b]

def otherCursor (q : Shape) : Cursor :=
  {q.startCursor.step (q.yes.atPoint 0 0) with root := q.startCursor.root, base := q.startCursor.base}

def fork (q : Shape) : Piece :=
  let i := q.outerSlot+3
  let j := q.innerSlot+3
  let f := q.innerSlot+7
  let n := q.sizes.length
  let a := q.yes.single q.startCursor n i j
  let d := q.no.single {a.next with root := q.startCursor.root} n i j
  let hs := Chain.edges (test f true) (test f false) a.facts ++
    d.facts.map (E.imp (test f false)) ++ Forest.choices q.cuts f a.next d.next
  ⟨Forest.merge q.cuts a.next d.next,
   a.vars ++ d.vars ++ q.cuts.map (fun j => version j (d.next.ver j+1)),hs,
   fun vs h => q.yes.rows q.startCursor n i j vs (h ++ [test f true]) ++
     q.no.rows q.otherCursor n i j vs (h ++ [test f false])⟩

def control (q : Shape) : List Row :=
  let o := q.outerSlot
  let r := q.innerSlot
  let vs := q.armVars ++ q.fork.vars
  let hs := q.body ++ q.guardRead ++ q.fork.facts
  [row "fill" 1 "invariant_entry" 1 q.initVars q.setup (less (q.sizes.length+3) q.v),
   row "fill" 1 "invariant_preserved" 1 q.innerVars (q.inside false) (less (o+3) q.v),
   row "fill" 1 "termination" 1 q.innerVars (q.inside false ++ [less (o+3) q.v]) (rank o (o+3)),
   row "fill" 3 "overflow" 1 q.outerVars (q.outside true) (word 64 (dec o 1)),
   row "fill" 6 "invariant_entry" 1 q.innerInitVars q.innerInit (less (o+4) q.w),
   row "fill" 6 "invariant_preserved" 1 vs hs (less (r+3) q.w),
   row "fill" 6 "termination" 1 vs (hs ++ [less (r+3) q.w]) (rank r (r+3)),
   row "fill" 8 "overflow" 1 q.innerVars (q.inside true) (word 64 (dec r 1)),
   row "fill" 10 "overflow" 1 q.bodyVars q.body (word 64 q.guardSum),
   row "fill" 11 "bounds" 1 (q.bodyVars ++ [temp 4]) (q.body ++ asNum (r+4) q.guardSum)
     (q.guardBound (r+4))]

def caller (q : Shape) : List Row :=
  q.control ++ q.fork.emit q.armVars (q.body ++ q.guardRead)
def core (q : Shape) := Chain.helper ++ q.caller
def exit (q : Shape) : List Row :=
  Forest.posts q.posts 39 (rootAt q.cuts (q.sizes.length+4)) q.outerVars (q.outside false)
def goals (q : Shape) := q.core ++ q.exit

end Shape

structure Matches (q : Shape) (v : Inventory) : Prop where
  raw : q.goals = v.rows
  printed : v.checked = true

end Makoto.S1.Grid
