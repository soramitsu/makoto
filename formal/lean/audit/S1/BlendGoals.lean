import BlendSyntax
import DispatchGoals
import SignedSliceGoals

/-! Build each arithmetic row from the prefix before its result is bound.
Keep the parent scope at the loop exit and advance all site, shadow and
temporary numbers through both arms of every branch. -/
namespace Makoto.S1.Blend
open Projection
open Cross (Vars Facts less dec rank)
open Forest (Cursor Piece)
open SignedSlice (signed bounds castTo)

def Code.loops : Code → Nat
  | .done => 0
  | .call _ more => more.loops
  | .loop _ _ _ body more => 1 + body.loops + more.loops
  | .branch _ _ _ y z more => y.loops + z.loops + more.loops

def startCursor (n nf : Nat) : Cursor := ⟨id,fun _ => 0,n+3+nf,0,0,0⟩
def inputs (n nf : Nat) : Vars :=
  Dispatch.inputs n ++ (List.range nf).map (fun f => ("x0_c" ++ toString f,.int))

def Shape.entry (q : Shape) : Facts :=
  let n := q.sizes.length
  let fs := List.range q.factors.length
  Forest.arrays q.sizes 0 ++ [word 64 (.iv n),word 8 (.iv (n+1)),word 64 (.iv (n+2))] ++
  fs.map (fun f => signed (.iv (n+3+f))) ++
  [.le (.num q.low) (.iv n),less n q.l,less (n+2) q.m] ++
  fs.flatMap (fun f => bounds (q.factor f) (n+3+f))

structure Cut extends Dispatch.Cut where
  parent : Nat
  f : Nat

namespace Cut

def inside (a : Cut) : Cursor :=
  ⟨a.root,fun i => if i ∈ a.js then a.s.ver i+1 else a.s.ver i,
    a.r+9,a.s.site+10,a.s.temp+2,a.s.shadow⟩
def outside (a : Cut) (p : Piece) : Cursor :=
  {p.next with root := a.root, base := a.r+2}

def localInt (a : Cut) (name : String) : Decl := ("x0_" ++ name ++ toString a.depth,.int)
def first (a : Cut) := a.toCut.bodyVars ++ [a.localInt "a"]
def secondVars (a : Cut) := a.first ++ [a.localInt "d"]
def mulVars (a : Cut) := a.secondVars ++ [a.localInt "w"]
def sumVars (a : Cut) := a.mulVars ++ [a.localInt "h"]
def vars (a : Cut) := a.sumVars ++ [a.localInt "k"]

def product (a : Cut) : E .int := .mul (.iv (a.r+5)) (.iv (a.ns.length+3+a.f))
def sum (a : Cut) : E .int := .add (.iv (a.r+4)) (.iv (a.r+6))
def fromParent (a : Cut) := a.toCut.body ++ SignedSlice.bind (a.r+4) (.iv a.parent)
def fromCount (a : Cut) := a.fromParent ++ SignedSlice.bind (a.r+5) (.iv (a.r+3))
def weighted (a : Cut) := a.fromCount ++ SignedSlice.bind (a.r+6) a.product
def total (a : Cut) := a.weighted ++ SignedSlice.bind (a.r+7) a.sum
def facts (a : Cut) := a.total ++ castTo (a.r+8) (a.r+7)

def block (a : Cut) (p : Piece) : Piece :=
  ⟨a.outside p,a.cutVars,a.cut false,fun vs hs =>
    let vars := vs ++ a.vars
    let facts := hs ++ a.facts
    let after := facts ++ p.facts
    let j := a.s.site
    [row "fill" (j+1) "invariant_entry" 1 (vs ++ a.initVars) (hs ++ a.init) (less a.s.base a.cap),
     row "fill" (j+1) "invariant_preserved" 1 (vars ++ p.vars) after (less (a.r+3) a.cap),
     row "fill" (j+1) "termination" 1 (vars ++ p.vars)
       (after ++ [less (a.r+3) a.cap]) (rank a.r (a.r+3)),
     row "fill" (j+3) "overflow" 1 (vs ++ a.cutVars) (hs ++ a.cut true) (word 64 (dec a.r 1)),
     row "fill" (j+5) "overflow" 1 (vs ++ a.toCut.bodyVars) (hs ++ a.toCut.body) (signed (.iv a.parent)),
     row "fill" (j+6) "overflow" 1 (vs ++ a.first) (hs ++ a.fromParent) (signed (.iv (a.r+3))),
     row "fill" (j+7) "overflow" 1 (vs ++ a.secondVars) (hs ++ a.fromCount) (signed a.product),
     row "fill" (j+8) "overflow" 1 (vs ++ a.mulVars) (hs ++ a.weighted) (signed a.sum),
     row "fill" (j+9) "overflow" 1 (vs ++ a.sumVars) (hs ++ a.total) (word 64 (.iv (a.r+7)))] ++
    p.emit vars facts⟩

end Cut

abbrev load := Dispatch.load

def Code.gen (ns : List Nat) : Code → Nat → Nat → Cursor → Piece
  | .done,_,_,s => ⟨s,[],[],fun _ _ => []⟩
  | .call g more,i,d,s => (s.single ns.length i g).seq (more.gen ns i d (s.step g))
  | .loop b cap f body more,i,d,s =>
    let a : Cut := ⟨⟨ns,cuts ns.length body,s,b,cap,d⟩,i,f⟩
    let p := body.gen ns (a.r+8) (d+1) a.inside
    (a.block p).seq (more.gen ns i (d+1+body.loops) (a.outside p))

  | .branch r o t y z more,i,d,s =>
    let read := load s i r o
    let f := read.next
    let a := y.gen ns i d f.enter
    let b := z.gen ns i (d+y.loops) {a.next with root := s.root, base := f.base+1}
    let w := z.gen ns i (d+y.loops) {a.next with root := s.root}
    let join := f.join (s.base+2) t (Forest.modified ns.length a.next w.next) a b w
    read.seq (join.seq (more.gen ns i (d+y.loops+z.loops) join.next))

def Shape.piece (q : Shape) :=
  q.code.gen q.sizes q.sizes.length 0 (startCursor q.sizes.length q.factors.length)
def Shape.exit (q : Shape) :=
  Forest.posts q.posts q.piece.next.site q.piece.next.root
    (inputs q.sizes.length q.factors.length ++ q.piece.vars) (q.entry ++ q.piece.facts)
def Shape.goals (q : Shape) :=
  Chain.helper ++ q.piece.emit (inputs q.sizes.length q.factors.length) q.entry ++ q.exit

structure Matches (q : Shape) (v : Inventory) : Prop where
  raw : q.goals = v.rows
  printed : v.checked true = true

end Makoto.S1.Blend
