import DispatchSyntax
import GridGoals

/-! A guard has a checked index, its alias, a byte and a decision.
The two arm-local inventories start at the same binder number. The
continuation includes the guarded facts of both arms and the joined
root versions. A loop exits with the versions of its cut. -/
namespace Makoto.S1.Dispatch
open Projection
open Cross (Vars Facts asNum less dec rank)
open Forest (Cursor Piece version)
open Grid (cutFacts counter down)

def Code.loops : Code → Nat
  | .done => 0
  | .call _ more => more.loops
  | .loop _ _ body more => 1 + body.loops + more.loops

  | .branch _ _ _ y z more => y.loops + z.loops + more.loops

def startCursor (n : Nat) : Cursor := ⟨id,fun _ => 0,n+3,0,0,0⟩
def inputs (n : Nat) : Vars := Forest.inputs n ++ [("x0_j",.int)]
def Shape.entry (q : Shape) : Facts :=
  let n := q.sizes.length
  Forest.arrays q.sizes 0 ++ [word 64 (.iv n),word 8 (.iv (n+1)),word 64 (.iv (n+2)),
    less n q.l,less (n+2) q.m]

structure Cut where
  ns : List Nat
  js : List Nat
  s : Cursor
  second : Bool
  cap : Nat
  depth : Nat

namespace Cut

def r (a : Cut) := a.s.base+1+a.js.length
def root (a : Cut) (i : Nat) :=
  if i ∈ a.js then a.s.base+1+a.js.idxOf i else a.s.root i
def inside (a : Cut) : Cursor :=
  ⟨a.root,fun i => if i ∈ a.js then a.s.ver i+1 else a.s.ver i,
    a.r+4,a.s.site+5,a.s.temp+2,a.s.shadow⟩
def outside (a : Cut) (p : Piece) : Cursor :=
  {p.next with root := a.root, base := a.r+2}

def initVars (a : Cut) : Vars := [("x0_n" ++ toString a.depth,.int)]
def cutVars (a : Cut) : Vars :=
  a.initVars ++ a.js.map (fun j => version j (a.s.ver j+1)) ++
    [("x1_n" ++ toString a.depth,.int),("t" ++ toString a.s.temp ++ "_0",.flag)]
def bodyVars (a : Cut) : Vars :=
  a.cutVars ++ [ArrayCall.temp (a.s.temp+1),("x2_n" ++ toString a.depth,.int)]

def init (a : Cut) : Facts := asNum a.s.base (.iv (seed a.second a.ns.length (a.ns.length+2)))
def cut (a : Cut) (b : Bool) : Facts :=
  a.init ++ cutFacts a.ns a.js (a.s.base+1) ++ counter a.r a.cap b
def body (a : Cut) : Facts := a.cut true ++ down a.r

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
     row "fill" (j+3) "overflow" 1 (vs ++ a.cutVars) (hs ++ a.cut true) (word 64 (dec a.r 1))] ++
    p.emit vars facts⟩

end Cut

def load (s : Cursor) (i r o : Nat) : Piece :=
  let u := s.base
  let v := s.root r
  let sum := Cross.add i o
  let bound := fun k => E.lt (.iv k) (.len (.bv v))
  ⟨{s with base := u+3, site := s.site+3, temp := s.temp+3},
   [ArrayCall.temp s.temp,ArrayCall.temp (s.temp+1),ArrayCall.temp (s.temp+2)],
   asNum u sum ++ asNum (u+1) (.iv u) ++
     [bound (u+1),.eq (.iv (u+2)) (.get (.bv v) (.iv (u+1))),word 8 (.iv (u+2))],
   fun vs hs =>
     [row "fill" s.site "overflow" 1 vs hs (word 64 sum),
      row "fill" (s.site+1) "bounds" 1 (vs ++ [ArrayCall.temp s.temp]) (hs ++ asNum u sum)
        (bound u)]⟩

def Code.gen (ns : List Nat) : Code → Nat → Nat → Cursor → Piece
  | .done,_,_,s => ⟨s,[],[],fun _ _ => []⟩
  | .call g more,i,d,s => (s.single ns.length i g).seq (more.gen ns i d (s.step g))
  | .loop b cap body more,i,d,s =>
    let a : Cut := ⟨ns,cuts ns.length body,s,b,cap,d⟩
    let p := body.gen ns (a.r+3) (d+1) a.inside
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
  q.code.gen q.sizes q.sizes.length 0 (startCursor q.sizes.length)
def Shape.exit (q : Shape) :=
  Forest.posts q.posts q.piece.next.site q.piece.next.root
    (inputs q.sizes.length ++ q.piece.vars) (q.entry ++ q.piece.facts)
def Shape.goals (q : Shape) :=
  Chain.helper ++ q.piece.emit (inputs q.sizes.length) q.entry ++ q.exit

structure Matches (q : Shape) (v : Inventory) : Prop where
  raw : q.goals = v.rows
  printed : v.checked = true

end Makoto.S1.Dispatch
