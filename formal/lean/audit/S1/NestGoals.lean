import NestSyntax
import GridGoals

/-! One scope per loop depth. The loop cut replaces only the roots
written in the two arms. Loop preservation uses the next loop's exit
or, at the bottom, the guarded facts after both allocation matches. -/
namespace Makoto.S1.Nest
open Projection
open Cross (Vars Facts asNum test rank less)
open Forest (Cursor Piece version)
open ArrayCall (temp)
open Grid (counter down cutFacts rootAt)

structure Scope where
  depth : Nat
  base : Nat
  last : Nat
  sum : Nat
  root : Nat → Nat
  vs : Vars
  hs : Facts

def Shape.initialScope (q : Shape) : Scope :=
  let n := q.sizes.length
  ⟨0,n+4,n+3,n+3,id,Forest.inputs n ++ [("x0_j",.int),("x0_h0",.int)],
    Forest.arrays q.sizes 0 ++ [word 64 (.iv n),word 8 (.iv (n+1)),word 64 (.iv (n+2)),
      less n q.l,less (n+2) q.m] ++ asNum (n+3) (.num 0)⟩

def Load.bound (a : Load) (s : Scope) (u : Nat) : E .prop :=
  .lt (.iv u) (.len (.bv (s.root a.root)))

def Load.facts (a : Load) (s : Scope) (u : Nat) : Facts :=
  asNum u (a.index.term s.last s.sum) ++ asNum (u+1) (.iv u) ++
    [a.bound s (u+1),.eq (.iv (u+2)) (.get (.bv (s.root a.root)) (.iv (u+1))),
     word 8 (.iv (u+2))]

def Load.rows (a : Load) (s : Scope) (u site t : Nat) (vs : Vars) (hs : Facts) :=
  let index := a.index.term s.last s.sum
  [row "fill" site "overflow" 1 vs hs (word 64 index),
   row "fill" (site+1) "bounds" 1 (vs ++ [temp t]) (hs ++ asNum u index) (a.bound s u)]

def compareFact (gt : Bool) (u : Nat) : E .prop :=
  .flagEq (.fv (u+6)) (if gt then .flagGt (.iv (u+2)) (.iv (u+5))
    else .flagLt (.iv (u+2)) (.iv (u+5)))

namespace Scope

def site (s : Scope) := s.depth*6+1
def tmp (s : Scope) := s.depth*2

def firstRows (s : Scope) (q : Shape) :=
  q.left.rows s s.base s.site s.tmp s.vs s.hs ++
  q.right.rows s (s.base+3) (s.site+3) (s.tmp+3)
    (s.vs ++ [temp s.tmp,temp (s.tmp+1),temp (s.tmp+2)]) (s.hs ++ q.left.facts s s.base)

def firstFacts (s : Scope) (q : Shape) :=
  s.hs ++ q.left.facts s s.base ++ q.right.facts s (s.base+3) ++ [compareFact q.gt s.base]

def pairVars (t : Nat) : Vars :=
  (List.range 6).map (fun j => temp (t+j)) ++ [("t" ++ toString (t+6) ++ "_0",.flag)]

def rhsPrefix (s : Scope) (q : Shape) (e : Extra) :=
  s.firstFacts q ++ [test (s.base+6) (!e.either)]

-- The opposite arm's declarations are absent from a reached RHS row.
def rhsRows (s : Scope) (q : Shape) (e : Extra) :=
  let vs := s.vs ++ pairVars s.tmp
  let hs := s.rhsPrefix q e
  let j := s.site + e.rhsOffset
  let t := s.tmp+8
  e.left.rows s (s.base+7) j t vs hs ++
  e.right.rows s (s.base+10) (j+3) (t+3)
    (vs ++ [temp t,temp (t+1),temp (t+2)]) (hs ++ e.left.facts s (s.base+7))

def moreRows (s : Scope) (q : Shape) :=
  match q.extra with
  | none => []
  | some e => s.rhsRows q e

def guardRows (s : Scope) (q : Shape) := s.firstRows q ++ s.moreRows q

def extraVars (s : Scope) (e : Extra) : Vars :=
  let v := fun (j : Nat) => ("t" ++ toString (s.tmp+7) ++ "_" ++ toString j,Kind.flag)
  let rhs := pairVars (s.tmp+8)
  (if e.either then [v 0] ++ rhs else rhs ++ [v 0]) ++ [v 1,v 2]

def armVars (s : Scope) (q : Shape) : Vars :=
  s.vs ++ pairVars s.tmp ++ (match q.extra with | none => [] | some e => s.extraVars e)

def rhsFacts (s : Scope) (e : Extra) (r : Nat) :=
  e.left.facts s r ++ e.right.facts s (r+3) ++ [compareFact e.gt r]

-- The merged path contains both arms' variables. In a disjunction
-- the constant true assignment precedes the conditional read binders.
def shortFacts (s : Scope) (e : Extra) : Facts :=
  let v := s.base+7
  let y := test (s.base+6) true
  let z := test (s.base+6) false
  let copy := fun i j => E.flagEq (.fv i) (.fv j)
  let pass := if e.either then [test v true] else s.rhsFacts e v ++ [copy (v+7) (v+6)]
  let fail := if e.either then s.rhsFacts e (v+1) ++ [copy (v+8) (v+7)] else [test (v+8) false]
  let first := if e.either then v else v+7
  Chain.edges y z pass ++ fail.map (E.imp z) ++
    [.imp y (copy (v+9) first),.imp z (copy (v+9) (v+8))]

def readFacts (s : Scope) (q : Shape) :=
  s.firstFacts q ++ (match q.extra with | none => [] | some e => s.shortFacts e)

def arm (s : Scope) (q : Shape) (b : Bool) :=
  s.readFacts q ++ [test (s.base+6+q.extraBinders) b]

def firstCursor (s : Scope) (q : Shape) : Cursor :=
  ⟨s.root,fun i => if i ∈ q.cuts then s.depth else 0,
    s.base+7+q.extraBinders,s.site+8+q.extraSites,s.tmp+7+q.extraSlots,0⟩

def otherCursor (s : Scope) (q : Shape) : Cursor :=
  let c := s.firstCursor q
  {c.step (q.yes.atPoint 0 0) with root := s.root, base := c.base}

def join (s : Scope) (q : Shape) : Vars × Facts :=
  let n := q.sizes.length
  let f := s.base+6+q.extraBinders
  let a := q.yes.single (s.firstCursor q) n s.last s.sum
  let d := q.no.single {a.next with root := s.root} n s.last s.sum
  let hs := Chain.edges (test f true) (test f false) a.facts ++
    d.facts.map (E.imp (test f false)) ++ Forest.choices q.cuts f a.next d.next
  (s.armVars q ++ a.vars ++ d.vars ++ q.cuts.map (fun j => version j (d.next.ver j+1)),
    s.readFacts q ++ hs)

def leaf (s : Scope) (q : Shape) :=
  s.guardRows q ++
    (q.yes.rows (s.firstCursor q) q.sizes.length s.last s.sum (s.armVars q) (s.arm q true) ++
     q.no.rows (s.otherCursor q) q.sizes.length s.last s.sum (s.armVars q) (s.arm q false))

def slot (s : Scope) (q : Shape) := s.base+1+q.cuts.length

def initVars (s : Scope) := s.vs ++ [("x0_n" ++ toString s.depth,Kind.int)]

def initFacts (s : Scope) (q : Shape) (d : Layer) :=
  s.hs ++ asNum s.base (.iv (d.seed q.sizes.length (q.sizes.length+2)))

def cutVars (s : Scope) (q : Shape) : Vars :=
  s.initVars ++ q.cuts.map (fun i => version i (s.depth+1)) ++
    [("x1_n" ++ toString s.depth,.int),("t" ++ toString s.tmp ++ "_0",.flag)]

def cut (s : Scope) (q : Shape) (d : Layer) (b : Bool) :=
  s.initFacts q d ++ cutFacts q.sizes q.cuts (s.base+1) ++ counter (s.slot q) d.cap b

def subVars (s : Scope) (q : Shape) : Vars :=
  s.cutVars q ++ [temp (s.tmp+1),("x2_n" ++ toString s.depth,.int)]

def subFacts (s : Scope) (q : Shape) (d : Layer) :=
  s.cut q d true ++ down (s.slot q)

def plus (s : Scope) (q : Shape) : E .int := .add (.iv s.sum) (.iv (s.slot q+3))

def push (s : Scope) (q : Shape) (d : Layer) : Scope :=
  let r := s.slot q
  ⟨s.depth+1,r+5,r+3,r+4,rootAt q.cuts (s.base+1),
    s.subVars q ++ [("x0_h" ++ toString (s.depth+1),.int)],
    s.subFacts q d ++ asNum (r+4) (s.plus q)⟩

def after (s : Scope) (q : Shape) : List Layer → Vars × Facts
  | [] => s.join q
  | d::_ => (s.cutVars q,s.cut q d false)

def control (s : Scope) (q : Shape) (d : Layer) (ds : List Layer) : List Row :=
  let r := s.slot q
  let out := (s.push q d).after q ds
  [row "fill" (s.site+1) "invariant_entry" 1 s.initVars (s.initFacts q d) (less s.base d.cap),
   row "fill" (s.site+1) "invariant_preserved" 1 out.1 out.2 (less (r+3) d.cap),
   row "fill" (s.site+1) "termination" 1 out.1 (out.2 ++ [less (r+3) d.cap]) (rank r (r+3)),
   row "fill" (s.site+3) "overflow" 1 (s.cutVars q) (s.cut q d true) (word 64 (Cross.dec r 1)),
   row "fill" (s.site+5) "overflow" 1 (s.subVars q) (s.subFacts q d) (word 64 (s.plus q))]

def steps (q : Shape) : Scope → List Layer → List Row
  | s,[] => s.leaf q
  | s,d::ds => s.control q d ds ++ steps q (s.push q d) ds

end Scope

def Shape.core (q : Shape) := Chain.helper ++ Scope.steps q q.initialScope q.layers

def Shape.exit (q : Shape) :=
  let s := q.initialScope
  Forest.posts q.posts (q.layers.length*6+33+q.extraSites) (Grid.rootAt q.cuts (s.base+1))
    (s.cutVars q) (s.cut q (q.layers.headD ⟨false,0⟩) false)

def Shape.goals (q : Shape) := q.core ++ q.exit

structure Matches (q : Shape) (v : Inventory) : Prop where
  raw : q.goals = v.rows
  printed : v.checked = true

end Makoto.S1.Nest
