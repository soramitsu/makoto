import FrameLoopSyntax
import DispatchGoals

/-! The entry, cut and back edge each have separate checks of the
invariant's two reads. The postcondition sees the cut versions
when the loop test is false. -/
namespace Makoto.S1.FrameLoop
open Projection
open Cross (Facts Vars less asNum dec rank array)
open Forest (Cursor)

def vars := Dispatch.inputs 3
def initVars : Vars := vars ++ [("x0_n0",.int)]
def cutVars : Vars := initVars ++ [Forest.version 0 1,Forest.version 2 1,("x1_n0",.int)]
def headVars : Vars := cutVars ++ [("t0_0",.flag)]
def bodyVars : Vars := headVars ++ [ArrayCall.temp 1,("x2_n0",.int)]
def cursor : Cursor :=
  ⟨fun r => if r = 0 then 7 else if r = 2 then 8 else r,
   fun r => if r = 1 then 0 else 1,13,5,2,0⟩

namespace Shape

def address (q : Shape) := Cross.add 3 q.offset
def wf (q : Shape) (r : Nat) : E .prop :=
  .and (.le (.num 0) q.address) (.lt q.address (.len (.bv r)))
def read (q : Shape) (r : Nat) : E .int := .get (.bv r) q.address
def inv (q : Shape) (r : Nat) : E .prop := .eq (q.read r) (q.read q.root)

def entry (q : Shape) : Facts :=
  Forest.arrays q.sizes 0 ++ [word 64 (.iv 3),word 8 (.iv 4),word 64 (.iv 5),less 3 q.l,less 5 q.m]
def input (q : Shape) := q.entry ++ [.lt (q.read q.root) (.num q.pre)]
def init (q : Shape) := q.input ++ asNum 6 (.iv 5)
def cut (q : Shape) :=
  q.init ++ [array 7 q.n0,array 8 q.n2,word 64 (.iv 9),less 9 q.cap]
def head (q : Shape) (b : Bool) :=
  q.cut ++ [q.inv (cursor.root q.root),.flagEq (.fv 10) (.flagGt (.iv 9) (.num 0)),Cross.test 10 b]
def body (q : Shape) := q.head true ++ Grid.down 9
def back (q : Shape) := q.body ++ cursor.after 3 3 q.call
def afterVars (q : Shape) := bodyVars ++ (cursor.single 3 3 q.call).vars
def result (q : Shape) := (cursor.step q.call).root q.root

def checks (q : Shape) : List Row :=
  let entryScope := q.init ++ [less 6 q.cap]
  let backScope := q.back ++ [less 12 q.cap]
  [⟨"main::fill#d.spec_wf.1","spec_wf",vars,q.entry,q.wf q.root⟩,
   ⟨"main::fill#d.spec_wf.2","spec_wf",vars ++ Forest.versions 3 1,q.input ++ Forest.arrays q.sizes 6,
     q.wf (6+q.root)⟩,
   row "fill" 1 "invariant_entry" 1 initVars q.init (less 6 q.cap),
   row "fill" 1 "spec_wf" 1 initVars entryScope (q.wf q.root),
   row "fill" 1 "spec_wf" 2 initVars entryScope (q.wf q.root),
   row "fill" 1 "invariant_entry" 2 initVars entryScope (q.inv q.root),
   row "fill" 1 "spec_wf" 3 cutVars q.cut (q.wf (cursor.root q.root)),
   row "fill" 1 "spec_wf" 4 cutVars q.cut (q.wf q.root),
   row "fill" 1 "invariant_preserved" 1 q.afterVars q.back (less 12 q.cap),
   row "fill" 1 "spec_wf" 5 q.afterVars backScope (q.wf q.result),
   row "fill" 1 "spec_wf" 6 q.afterVars backScope (q.wf q.root),
   row "fill" 1 "invariant_preserved" 2 q.afterVars backScope (q.inv q.result),
   row "fill" 1 "termination" 1 q.afterVars (backScope ++ [q.inv q.result]) (rank 9 12),
   row "fill" 3 "overflow" 1 headVars (q.head true) (word 64 (dec 9 1))]

def exit (q : Shape) : List Row :=
  [row "fill" 17 "postcondition" 1 headVars (q.head false)
    (.lt (q.read (cursor.root q.root)) (.num q.post))]

def goals (q : Shape) :=
  Chain.helper ++ q.checks ++ cursor.rows 3 3 q.call bodyVars q.body ++ q.exit

end Shape

structure Matches (q : Shape) (v : Inventory) : Prop where
  raw : q.goals = v.rows
  printed : v.checked = true

end Makoto.S1.FrameLoop
