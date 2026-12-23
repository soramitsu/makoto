import MultiFrameSyntax
import DispatchGoals

/-! The second invariant can use the first only after its own row
establishes it. Each preservation goal has a separate scope. The
outer back edge sees the inner exit versions of both mutable arrays. -/
namespace Makoto.S1.MultiFrame
open Projection
open Cross (Facts Vars less asNum dec rank array)
open Forest (Cursor version)
open ArrayCall (temp)

def vars := Dispatch.inputs 3
def initVars : Vars := vars ++ [("x0_n0",.int)]
def cutVars : Vars := initVars ++ [version 0 1,version 2 1,("x1_n0",.int)]
def headVars : Vars := cutVars ++ [("t0_0",.flag)]
def resetVars : Vars := headVars ++ [temp 1,("x2_n0",.int),("x0_n1",.int)]
def innerVars : Vars := resetVars ++ [version 0 2,version 2 2,("x1_n1",.int)]
def testVars : Vars := innerVars ++ [("t2_0",.flag)]
def downVars : Vars := testVars ++ [temp 3,("x2_n1",.int)]
def addVars : Vars := downVars ++ [("x0_offset",.int)]
def bodyVars : Vars := addVars ++ [("x0_idx",.int)]
def cursor : Cursor :=
  ⟨fun r => if r = 0 then 14 else if r = 2 then 15 else r,
   fun r => if r = 1 then 0 else 2,22,12,4,0⟩

def wf (r o : Nat) : E .prop :=
  .and (.le (.num 0) (Cross.add 3 o)) (.lt (Cross.add 3 o) (.len (.bv r)))
def read (r o : Nat) : E .int := .get (.bv r) (Cross.add 3 o)
def inv (r old o : Nat) : E .prop := .eq (read r o) (read old o)
def test (r o lim : Nat) : E .prop := .lt (read r o) (.num lim)
def offset : E .int := .add (.iv 3) (.iv 12)
def idx : E .int := .add (.iv 20) (.iv 19)

namespace Shape

def entry (q : Shape) : Facts :=
  Forest.arrays q.sizes 0 ++ [word 64 (.iv 3),word 8 (.iv 4),word 64 (.iv 5),less 3 q.l,less 5 q.m]
def input (q : Shape) := q.entry ++ [test 0 q.left q.pre,test 2 q.right q.pre']
def init (q : Shape) := q.input ++ asNum 6 (.iv 5)

def cut (q : Shape) (hs : Facts) (r n cap : Nat) :=
  hs ++ [array r q.n0,array (r+1) q.n2,word 64 (.iv n),less n cap]
def head (q : Shape) (hs : Facts) (r n cap : Nat) (b : Bool) :=
  q.cut hs r n cap ++ [inv r 0 q.left,inv (r+1) 2 q.right,
    .flagEq (.fv (n+1)) (.flagGt (.iv n) (.num 0)),Cross.test (n+1) b]

def outer (q : Shape) := q.head q.init 7 9 q.u
def reset (q : Shape) := q.outer true ++ Grid.down 9 ++ asNum 13 (.iv 5)
def inner (q : Shape) := q.head q.reset 14 16 q.v
def down (q : Shape) := q.inner true ++ Grid.down 16
def add (q : Shape) := q.down ++ asNum 20 offset
def body (q : Shape) := q.add ++ asNum 21 idx
def back (q : Shape) := q.body ++ cursor.after 3 21 q.call
def afterVars (q : Shape) := bodyVars ++ (cursor.single 3 21 q.call).vars

def declarations (q : Shape) : List Row :=
  let outVars := vars ++ Forest.versions 3 1
  let out := q.input ++ Forest.arrays q.sizes 6
  [⟨"main::fill#d.spec_wf.1","spec_wf",vars,q.entry,wf 0 q.left⟩,
   ⟨"main::fill#d.spec_wf.2","spec_wf",vars,q.entry ++ [test 0 q.left q.pre],wf 2 q.right⟩,
   ⟨"main::fill#d.spec_wf.3","spec_wf",outVars,out,wf 6 q.left⟩,
   ⟨"main::fill#d.spec_wf.4","spec_wf",outVars,out ++ [test 6 q.left q.post],wf 8 q.right⟩]

def frames (q : Shape) (site n r s cap k : Nat) (kind : String) (vs : Vars) (hs : Facts) :=
  let left := hs ++ [less n cap]
  let right := left ++ [inv r 0 q.left]
  [row "fill" site kind 1 vs hs (less n cap),
   row "fill" site "spec_wf" k vs left (wf r q.left),
   row "fill" site "spec_wf" (k+1) vs left (wf 0 q.left),
   row "fill" site kind 2 vs left (inv r 0 q.left),
   row "fill" site "spec_wf" (k+2) vs right (wf s q.right),
   row "fill" site "spec_wf" (k+3) vs right (wf 2 q.right),
   row "fill" site kind 3 vs right (inv s 2 q.right)]

def cutRows (q : Shape) (site r n cap : Nat) (vs : Vars) (hs : Facts) :=
  let left := q.cut hs r n cap
  let right := left ++ [inv r 0 q.left]
  [row "fill" site "spec_wf" 5 vs left (wf r q.left),
   row "fill" site "spec_wf" 6 vs left (wf 0 q.left),
   row "fill" site "spec_wf" 7 vs right (wf (r+1) q.right),
   row "fill" site "spec_wf" 8 vs right (wf 2 q.right)]

def finish (q : Shape) (site n r s cap : Nat) (vs ws : Vars) (hs before : Facts) :=
  [row "fill" site "termination" 1 vs (hs ++ [less (n+3) cap,inv r 0 q.left,inv s 2 q.right])
     (rank n (n+3)),
   row "fill" (site+2) "overflow" 1 ws before (word 64 (dec n 1))]

def outside (q : Shape) :=
  q.frames 1 6 0 2 q.u 1 "invariant_entry" initVars q.init ++
  q.cutRows 1 7 9 q.u cutVars q.init ++
  q.frames 1 12 14 15 q.u 9 "invariant_preserved" testVars (q.inner false) ++
  q.finish 1 9 14 15 q.u testVars headVars (q.inner false) (q.outer true)

def inside (q : Shape) :=
  q.frames 6 13 7 8 q.v 1 "invariant_entry" resetVars q.reset ++
  q.cutRows 6 14 16 q.v innerVars q.reset ++
  q.frames 6 19 41 42 q.v 9 "invariant_preserved" q.afterVars q.back ++
  q.finish 6 16 41 42 q.v q.afterVars testVars q.back (q.inner true)

def sums (q : Shape) :=
  [row "fill" 10 "overflow" 1 downVars q.down (word 64 offset),
   row "fill" 11 "overflow" 1 addVars q.add (word 64 idx)]

def exit (q : Shape) :=
  [row "fill" 24 "postcondition" 1 headVars (q.outer false) (test 7 q.left q.post),
   row "fill" 24 "postcondition" 2 headVars (q.outer false) (test 8 q.right q.post')]

def goals (q : Shape) :=
  Chain.helper ++ q.declarations ++ q.outside ++ q.inside ++ q.sums ++
    cursor.rows 3 21 q.call bodyVars q.body ++ q.exit

end Shape

structure Matches (q : Shape) (v : Inventory) : Prop where
  raw : q.goals = v.rows
  printed : v.checked = true

end Makoto.S1.MultiFrame
