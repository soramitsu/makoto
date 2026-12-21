import InterleaveSyntax
import GridGoals

/-! Loop entry, preservation and termination precede checked subtraction
and multiplication, then optional addition in Ukehi order. The continuation retains the cut,
discarding the body's binders but consuming its versions and site IDs. -/
namespace Makoto.S1.Interleave
open Projection
open Cross (Vars Facts asNum less dec rank)
open Forest (Cursor Piece version)
open Grid (cutFacts counter down)

def Code.loops : Code → Nat
  | .done => 0
  | .call _ more => more.loops
  | .loop _ _ _ body more => 1 + body.loops + more.loops

def startCursor (n : Nat) : Cursor := ⟨id,fun _ => 0,n+4,0,0,0⟩
def inputs (n : Nat) : Vars := Forest.inputs n ++ [("x0_j",.int),("x0_scale",.int)]
def Shape.entry (q : Shape) : Facts :=
  let n := q.sizes.length
  Forest.arrays q.sizes 0 ++ [word 64 (.iv n),word 8 (.iv (n+1)),word 64 (.iv (n+2)),
    word 64 (.iv (n+3)),less n q.l,less (n+2) q.m,less (n+3) q.maxScale]

structure Cut where
  ns : List Nat
  js : List Nat
  s : Cursor
  second : Bool
  cap : Nat
  depth : Nat
  parent : Nat
  acc : Bool

namespace Cut

def r (a : Cut) := a.s.base+1+a.js.length
def root (a : Cut) (i : Nat) :=
  if i ∈ a.js then a.s.base+1+a.js.idxOf i else a.s.root i
def key (a : Cut) := a.r+4+a.acc.toNat
def inside (a : Cut) : Cursor :=
  ⟨a.root,fun i => if i ∈ a.js then a.s.ver i+1 else a.s.ver i,
    a.r+5+a.acc.toNat,a.s.site+6+a.acc.toNat,a.s.temp+2,a.s.shadow⟩
def outside (a : Cut) (p : Piece) : Cursor :=
  {p.next with root := a.root, base := a.r+2}

def initVars (a : Cut) : Vars := [("x0_n" ++ toString a.depth,.int)]
def cutVars (a : Cut) : Vars :=
  a.initVars ++ a.js.map (fun j => version j (a.s.ver j+1)) ++
    [("x1_n" ++ toString a.depth,.int),("t" ++ toString a.s.temp ++ "_0",.flag)]
def downVars (a : Cut) : Vars :=
  a.cutVars ++ [ArrayCall.temp (a.s.temp+1),("x2_n" ++ toString a.depth,.int)]
def mulVars (a : Cut) : Vars := a.downVars ++
  [((if a.acc then "x0_w" else "x0_k") ++ toString a.depth,.int)]
def bodyVars (a : Cut) : Vars :=
  if a.acc then a.mulVars ++ [("x0_k" ++ toString a.depth,.int)] else a.mulVars

def init (a : Cut) : Facts := asNum a.s.base (.iv (seed a.second a.ns.length (a.ns.length+2)))
def cut (a : Cut) (b : Bool) : Facts :=
  a.init ++ cutFacts a.ns a.js (a.s.base+1) ++ counter a.r a.cap b
def sub (a : Cut) : Facts := a.cut true ++ down a.r
def product (a : Cut) : E .int := .mul (.iv (a.r+3)) (.iv (a.ns.length+3))
def scaled (a : Cut) : Facts := a.sub ++ asNum (a.r+4) a.product
def sum (a : Cut) : E .int := .add (.iv a.parent) (.iv (a.r+4))
def body (a : Cut) : Facts :=
  if a.acc then a.scaled ++ asNum (a.r+5) a.sum else a.scaled

def extra (a : Cut) (vs : Vars) (hs : Facts) : List Row :=
  if a.acc then
    [row "fill" (a.s.site+6) "overflow" 1 (vs ++ a.mulVars) (hs ++ a.scaled) (word 64 a.sum)]
  else []

def block (a : Cut) (p : Piece) : Piece :=
  ⟨a.outside p,a.cutVars,a.cut false,fun vs hs =>
    let vars := vs ++ a.bodyVars
    let facts := hs ++ a.body
    let after := facts ++ p.facts
    let j := a.s.site
    [row "fill" (j+1) "invariant_entry" 1 (vs ++ a.initVars) (hs ++ a.init) (less a.s.base a.cap),
     row "fill" (j+1) "invariant_preserved" 1 (vars ++ p.vars) after (less (a.r+3) a.cap),
     row "fill" (j+1) "termination" 1 (vars ++ p.vars)
       (after ++ [less (a.r+3) a.cap]) (rank a.r (a.r+3)),
     row "fill" (j+3) "overflow" 1 (vs ++ a.cutVars) (hs ++ a.cut true) (word 64 (dec a.r 1)),
     row "fill" (j+5) "overflow" 1 (vs ++ a.downVars) (hs ++ a.sub) (word 64 a.product)] ++
    a.extra vs hs ++ p.emit vars facts⟩

end Cut

def Code.gen (ns : List Nat) : Code → Nat → Nat → Cursor → Piece
  | .done,_,_,s => ⟨s,[],[],fun _ _ => []⟩
  | .call g more,i,d,s => (s.single ns.length i g).seq (more.gen ns i d (s.step g))
  | .loop b cap acc body more,i,d,s =>
    let a : Cut := ⟨ns,cuts ns.length body,s,b,cap,d,i,acc⟩
    let p := body.gen ns a.key (d+1) a.inside
    (a.block p).seq (more.gen ns i (d+1+body.loops) (a.outside p))

def Shape.piece (q : Shape) :=
  q.code.gen q.sizes q.sizes.length 0 (startCursor q.sizes.length)
def Shape.exit (q : Shape) :=
  Forest.posts q.posts q.piece.next.site q.piece.next.root
    (inputs q.sizes.length ++ q.piece.vars) (q.entry ++ q.piece.facts)
def Shape.goals (q : Shape) :=
  Chain.helper ++ q.piece.emit (inputs q.sizes.length) q.entry ++ q.exit

structure Matches (q : Shape) (v : Inventory) : Prop where
  raw : q.goals = v.rows
  printed : v.checked = true

end Makoto.S1.Interleave
