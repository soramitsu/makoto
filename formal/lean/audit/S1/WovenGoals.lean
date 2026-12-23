import WovenSyntax
import SignedTreeGoals
import DispatchSufficient

/-! The first formal is shared. Each mutable formal supplies a result,
a splice and a joined root. -/
namespace Makoto.S1.Woven
open Projection
open Cross (Vars Facts bounds required part someTest)
open Forest (Cursor Piece version)
open Chain (putBack chooseRoot edges)

structure Site where
  shape : Shape
  s : Cursor
  pos : Nat

namespace Site
abbrev n (a : Site) := a.shape.n
def writes (a : Site) := List.range' 1 (a.n-1)
def slot (a : Site) (j : Nat) := a.s.base+3+2*j
def reply (a : Site) (j : Nat) := a.slot a.n+(j-1)
def result (a : Site) (j : Nat) := a.reply j+(a.n-1)
def joined (a : Site) (j : Nat) := a.result j+(a.n-1)
def alias (a : Site) (j : Nat) :=
  bounds (a.s.root j) (a.slot j) (.iv a.pos) (.num (a.shape.stop j))
def prior (a : Site) (hs : Facts) (j : Nat) :=
  hs ++ a.s.grant a.n ++ (List.range j).flatMap a.alias

def pair (a : Site) (vs : Vars) (hs : Facts) (j : Nat) :=
  let v := vs ++ a.s.names (2*j)
  let h := a.prior hs j
  [row "fill" (a.s.site+2+j) "bounds" 1 v h (.le (.iv a.pos) (.num (a.shape.stop j))),
   row "fill" (a.s.site+2+j) "bounds" 2 v h
     (.le (.num (a.shape.stop j)) (.len (.bv (a.s.root j))))]

def pre (a : Site) (vs : Vars) (hs : Facts) (j : Nat) :=
  row "fill" (a.s.site+2+a.n) "precondition" (j+1) (vs ++ a.s.names (2*a.n))
    (a.prior hs a.n) (required (a.s.root j) (a.slot j))

def rows (a : Site) (vs : Vars) (hs : Facts) :=
  (List.range a.n).flatMap (a.pair vs hs) ++ (List.range a.n).map (a.pre vs hs)

def restore (a : Site) : Facts :=
  a.writes.flatMap (fun j =>
    [sliceWF (.bv (a.reply j)),.eq (.len (.bv (a.reply j))) (.len (part (a.s.root j) (a.slot j)))]) ++
  a.writes.map (fun j =>
    .eq (.len (.bv (a.reply j))) (.sub (.iv (a.slot j+1)) (.iv (a.slot j)))) ++
  a.writes.map (fun j => putBack (a.s.root j) (a.slot j) (a.reply j) (a.result j))

def after (a : Site) : Facts :=
  let y := someTest (a.s.base+1) true
  let z := someTest (a.s.base+1) false
  a.s.alloc a.n ++ edges y z
    (Cross.unpack a.s.base ++ (List.range a.n).flatMap a.alias ++ a.restore) ++
    a.writes.flatMap (fun j => chooseRoot y z (a.s.root j) (a.result j) (a.joined j))

def next (a : Site) : Cursor :=
  ⟨fun j => if j ∈ a.writes then a.joined j else a.s.root j,
   fun j => if j ∈ a.writes then a.s.ver j+2 else a.s.ver j,
   a.slot a.n + 3*(a.n-1),a.s.site+3+a.n,a.s.temp+1+2*a.n,a.s.shadow+1⟩

def block (a : Site) : Piece :=
  let vs := a.s.names (2*a.n) ++ a.writes.map (fun j =>
    ("cw" ++ toString (a.s.site+2+a.n) ++ "_" ++ toString (j-1),Kind.bytes)) ++
    a.writes.map (fun j => version j (a.s.ver j+1)) ++ a.writes.map (fun j => version j (a.s.ver j+2))
  ⟨a.next,vs,a.after,a.rows⟩

end Site

namespace Shape
open SignedSlice (signed castTo)
open Cross (asNum less test)

def inputs (q : Shape) := Dispatch.inputs q.n ++ [("x0_c",Kind.int)]
def entry (q : Shape) : Facts :=
  Forest.arrays q.sizes 0 ++ [word 64 (.iv q.n),word 8 (.iv (q.n+1)),word 64 (.iv (q.n+2)),
    signed (.iv (q.n+3)),less q.n q.u,less (q.n+2) q.v] ++
    SignedSlice.bounds ⟨q.low,q.high⟩ (q.n+3)

def outer (q : Shape) : Dispatch.Cut :=
  ⟨q.sizes,List.range' 1 (q.n-1),⟨id,fun _ => 0,q.n+4,0,0,0⟩,false,q.u,0⟩
def inner (q : Shape) : Dispatch.Cut :=
  ⟨q.sizes,q.outer.js,q.outer.inside,true,q.v,1⟩
def u0 (q : Shape) := q.inner.r+4
def before (q : Shape) : Site :=
  ⟨q,{q.inner.inside with base := q.u0+6,site := 16},q.u0+4⟩
def read (q : Shape) : Piece :=
  let s := q.before.next
  let u := s.base
  let r := s.root 1
  ⟨{s with base := u+2, site := s.site+2,temp := s.temp+2},
   [ArrayCall.temp s.temp,ArrayCall.temp (s.temp+1)],
   asNum u (.iv q.before.pos) ++ [.lt (.iv u) (.len (.bv r)),
     .eq (.iv (u+1)) (.get (.bv r) (.iv u)),word 8 (.iv (u+1))],
   fun vs hs => [row "fill" s.site "bounds" 1 vs hs (.lt (.iv q.before.pos) (.len (.bv r)))]⟩
def later (q : Shape) : Site := ⟨q,q.read.next.enter,q.u0+5⟩
def branch (q : Shape) : Piece :=
  let b : Piece := ⟨{q.later.next with root := q.read.next.root},[],[],fun _ _ => []⟩
  q.read.next.join (q.before.next.base+1) q.threshold q.before.writes q.later.block b b
def calls (q : Shape) := q.before.block.seq (q.read.seq q.branch)

def compute (q : Shape) : Piece :=
  let t := q.u0
  let a := E.iv (q.outer.r+3)
  let b := E.iv (q.inner.r+3)
  let d := E.sub (.iv t) (.iv (t+1))
  let h := E.add (.iv (t+2)) (.iv (q.n+3))
  SignedTree.prepend "x0_a" 10 "overflow" (signed a) (SignedSlice.bind t a) <|
  SignedTree.prepend "x0_b" 11 "overflow" (signed b) (SignedSlice.bind (t+1) b) <|
  SignedTree.prepend "x0_d" 12 "overflow" (signed d) (SignedSlice.bind (t+2) d) <|
  SignedTree.prepend "x0_h" 13 "overflow" (signed h) (SignedSlice.bind (t+3) h) <|
  SignedTree.prepend "x0_k" 14 "overflow" (word 64 (.iv (t+3))) (castTo (t+4) (t+3)) <|
  SignedTree.prepend "x0_m" 15 "overflow" (word 64 (.iv (q.n+3))) (castTo (t+5) (q.n+3)) q.calls

def goals (q : Shape) :=
  (List.range q.n).map (WideMix.helperRow q.n) ++
    (q.outer.block (q.inner.block q.compute)).emit q.inputs q.entry
end Shape

structure Matches (q : Shape) (v : Inventory) : Prop where
  raw : q.goals = v.rows
  printed : v.checked true = true

end Makoto.S1.Woven
