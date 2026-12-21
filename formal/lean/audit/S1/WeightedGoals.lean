import WeightedSyntax
import NestGoals

/-! A guard contributes rows in evaluation order. In a short-circuit
join the right subtree has a local context for its own checks, and
a separate position in the merged hypotheses used after the join. -/
namespace Makoto.S1.Weighted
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


def Scope.view (s : Scope) : Nest.Scope := ⟨s.depth,s.base,s.last,s.sum,s.root,s.vs,s.hs⟩

def Cmp.fact (op : Cmp) (r : Nat) : E .prop :=
  let x := E.iv (r+2)
  let y := E.iv (r+5)
  .flagEq (.fv (r+6)) (match op with
    | .lt => .flagLt x y
    | .gt => .flagGt x y
    | .le => .flagLe x y
    | .ge => .flagGe x y
    | .eq => .flagIntEq x y
    | .ne => .flagIntNe x y)

theorem Cmp.fact_iff (op : Cmp) (ρ : Env) (r : Nat) :
    (op.fact r).eval ρ 0 ↔ ρ.flags (r+6) = op.test (ρ.ints (r+2)) (ρ.ints (r+5)) := by
  cases op <;> rfl

namespace Guard

def flag (t v : Nat) : Decl := ("t" ++ toString t ++ "_" ++ toString v,.flag)

def vars : Guard → Nat → Vars
  | .cmp .., t => Nest.Scope.pairVars t
  | .neg a, t => a.vars t ++ [flag (t+a.slots) 0]
  | .join e a b, t =>
    let x := t+a.slots
    let ys := b.vars (x+1)
    a.vars t ++ (if e then [flag x 0] ++ ys else ys ++ [flag x 0]) ++ [flag x 1,flag x 2]

def out (g : Guard) (r : Nat) := r + (g.binders-1)

def copy (r j : Nat) : E .prop := .flagEq (.fv r) (.fv j)

def merge (e : Bool) (f v n : Nat) (rhs : Facts) : Facts :=
  let y := test f true
  let z := test f false
  let pass := if e then [test v true] else rhs ++ [copy (v+n) (v+(n-1))]
  let fail := if e then rhs ++ [copy (v+n+1) (v+1+(n-1))] else [test (v+n+1) false]
  Chain.edges y z pass ++ fail.map (E.imp z) ++
    [.imp y (copy (v+n+2) (if e then v else v+n)),.imp z (copy (v+n+2) (v+n+1))]

def facts (s : Scope) : Guard → Nat → Facts
  | .cmp l h op, r => l.facts s.view r ++ h.facts s.view (r+3) ++ [op.fact r]
  | .neg a, r =>
    a.facts s r ++ [.flagEq (.fv (r+a.binders)) (.bnot (.fv (a.out r)))]
  | .join e a b, r =>
    let v := r + a.binders
    a.facts s r ++ merge e (a.out r) v b.binders (b.facts s (if e then v+1 else v))

def rows (s : Scope) : Guard → Nat → Nat → Nat → Vars → Facts → List Row
  | .cmp l h _, r, site, t, vs, hs =>
    l.rows s.view r site t vs hs ++ h.rows s.view (r+3) (site+3) (t+3)
      (vs ++ [temp t,temp (t+1),temp (t+2)]) (hs ++ l.facts s.view r)
  | .neg a, r, site, t, vs, hs => a.rows s r site t vs hs
  | .join e a b, r, site, t, vs, hs =>
    a.rows s r site t vs hs ++
      b.rows s (r+a.binders) (site+a.sites+(if e then 2 else 1)) (t+a.slots+1)
        (vs ++ a.vars t) (hs ++ a.facts s r ++ [test (a.out r) (!e)])

end Guard

namespace Scope

def site (s : Scope) := s.depth*9+1
def tmp (s : Scope) := s.depth*2

def guardRows (s : Scope) (q : Shape) := q.guard.rows s s.base s.site s.tmp s.vs s.hs

def armVars (s : Scope) (q : Shape) := s.vs ++ q.guard.vars s.tmp
def readFacts (s : Scope) (q : Shape) := s.hs ++ q.guard.facts s s.base

def arm (s : Scope) (q : Shape) (b : Bool) :=
  s.readFacts q ++ [test (q.guard.out s.base) b]

def firstCursor (s : Scope) (q : Shape) : Cursor :=
  ⟨s.root,fun i => if i ∈ q.cuts then s.depth else 0,
    s.base+q.guard.binders,s.site+1+q.guard.sites,s.tmp+q.guard.slots,0⟩

def otherCursor (s : Scope) (q : Shape) : Cursor :=
  let c := s.firstCursor q
  {c.step (q.yes.atPoint 0 0) with root := s.root, base := c.base}

def join (s : Scope) (q : Shape) : Vars × Facts :=
  let n := q.sizes.length
  let f := q.guard.out s.base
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


def key (s : Scope) (q : Shape) := s.slot q+4
def prod (s : Scope) (q : Shape) (d : Layer) : E .int := .mul (.iv (s.key q)) (.num d.weight)
def shift (s : Scope) (d : Layer) : E .int := .add (.iv s.sum) (.num d.bias)
def plus (s : Scope) (q : Shape) : E .int := .add (.iv (s.key q+2)) (.iv (s.key q+1))

def localVar (s : Scope) (name : String) : Decl := ("x0_" ++ name ++ toString s.depth,.int)
def keyFacts (s : Scope) (q : Shape) (d : Layer) :=
  s.subFacts q d ++ asNum (s.key q) (.iv (s.slot q+3))
def prodFacts (s : Scope) (q : Shape) (d : Layer) :=
  s.keyFacts q d ++ asNum (s.key q+1) (s.prod q d)
def shiftFacts (s : Scope) (q : Shape) (d : Layer) :=
  s.prodFacts q d ++ asNum (s.key q+2) (s.shift d)

def push (s : Scope) (q : Shape) (d : Layer) : Scope :=
  ⟨s.depth+1,s.key q+4,s.key q,s.key q+3,rootAt q.cuts (s.base+1),
    s.subVars q ++ [s.localVar "k",s.localVar "w",s.localVar "b",
      ("x0_h" ++ toString (s.depth+1),.int)],
    s.shiftFacts q d ++ asNum (s.key q+3) (s.plus q)⟩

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
   row "fill" (s.site+6) "overflow" 1 (s.subVars q ++ [s.localVar "k"]) (s.keyFacts q d)
     (word 64 (s.prod q d)),
   row "fill" (s.site+7) "overflow" 1 (s.subVars q ++ [s.localVar "k",s.localVar "w"])
     (s.prodFacts q d) (word 64 (s.shift d)),
   row "fill" (s.site+8) "overflow" 1 (s.subVars q ++ [s.localVar "k",s.localVar "w",s.localVar "b"])
     (s.shiftFacts q d) (word 64 (s.plus q))]

def steps (q : Shape) : Scope → List Layer → List Row
  | s,[] => s.leaf q
  | s,d::ds => s.control q d ds ++ steps q (s.push q d) ds

end Scope

def Shape.core (q : Shape) := Chain.helper ++ Scope.steps q q.initialScope q.layers

def Shape.exit (q : Shape) :=
  let s := q.initialScope
  Forest.posts q.posts (q.layers.length*9+26+q.guard.sites) (Grid.rootAt q.cuts (s.base+1))
    (s.cutVars q) (s.cut q (q.layers.headD ⟨false,0,0,0⟩) false)

def Shape.goals (q : Shape) := q.core ++ q.exit

structure Matches (q : Shape) (v : Inventory) : Prop where
  raw : q.goals = v.rows
  printed : v.checked = true

end Makoto.S1.Weighted
