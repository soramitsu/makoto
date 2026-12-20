import MultiSyntax
import CrossFacts

/-! Generate the exact statement sequence. Each subtree consumes its own
statement numbers, temporaries and logical variables. A join creates two
new roots even when the last call borrowed them in the opposite order. -/
namespace Makoto.S1.Multi
open Projection
open Cross (Vars Facts test lengthEq array less asNum dec rank)

structure Cursor where
  root : Nat
  base : Nat
  site : Nat
  temp : Nat
  ver : Nat

structure Piece where
  next : Cursor
  vars : Vars
  facts : Facts
  emit : Vars → Facts → List Row

def Piece.seq (a b : Piece) : Piece :=
  ⟨b.next,a.vars ++ b.vars,a.facts ++ b.facts,
    fun vs hs => a.emit vs hs ++ b.emit (vs ++ a.vars) (hs ++ a.facts)⟩

def versions (v : Nat) : Vars := [Cross.version v,("x" ++ toString v ++ "_q",.bytes)]
def replies (j : Nat) (k : Kind) : Vars :=
  [("cw" ++ toString j ++ "_0",k),("cw" ++ toString j ++ "_1",k)]

def rootAt (r : Nat) (rev : Bool) := if rev then r+1 else r

def arg (i : Nat) : Option Nat → E .int
  | none => .iv i
  | some z => .num z

def check (r : Nat) (e : E .int) : E .prop := .lt e (.len (.bv r))
def index (r u : Nat) (e : E .int) := asNum u e ++ [check r (.iv u)]

def update (r dst i v : Nat) : E .prop :=
  .bytesEq (.bv dst) (.listSet (.bv r) (.iv i) (.iv v))

def Cursor.single (s : Cursor) (i : Nat) (rev : Bool) (fixed : Option Nat) : Piece :=
  let u := s.base
  let r := rootAt s.root rev
  let t := rootAt s.root (!rev)
  let first := index r u (arg i fixed)
  let second := index t (u+1) (.iv i)
  ⟨⟨u+4,u+6,s.site+3,s.temp+2,s.ver+1⟩,
    [ArrayCall.temp s.temp,ArrayCall.temp (s.temp+1)] ++ replies (s.site+2) .int ++ versions s.ver,
    first ++ second ++ [word 8 (.iv (u+2)),word 8 (.iv (u+3)),
      update r (rootAt (u+4) rev) u (u+2),update t (rootAt (u+4) (!rev)) (u+1) (u+3)],
    fun vs hs =>
      [row "fill" s.site "bounds" 1 vs hs (check r (arg i fixed)),
       row "fill" (s.site+1) "bounds" 1 (vs ++ [ArrayCall.temp s.temp]) (hs ++ first)
         (check t (.iv i))]⟩

def guardFact (f i cap : Nat) : E .prop := .flagEq (.fv f) (.flagLt (.iv i) (.num cap))

def join (f old new dst : Nat) (hs : Facts) : Facts :=
  Cross.joinFacts (test f true) (test f false) hs dst new old ++
    [.imp (test f true) (.bytesEq (.bv (dst+1)) (.bv (new+1))),
     .imp (test f false) (.bytesEq (.bv (dst+1)) (.bv (old+1)))]

def Cursor.enter (s : Cursor) : Cursor := { s with
  base := s.base+1, site := s.site+2, temp := s.temp+1 }

def Cursor.choose (s : Cursor) (i cap : Nat) (b : Piece) : Piece :=
  let f := guardFact s.base i cap
  let decl : Decl := ("t" ++ toString s.temp ++ "_0",.flag)
  ⟨{ b.next with root := b.next.base, base := b.next.base+2, ver := b.next.ver+1 },
    [decl] ++ b.vars ++ versions b.next.ver,
    [f] ++ join s.base s.root b.next.root b.next.base b.facts,
    fun vs hs => b.emit (vs ++ [decl]) (hs ++ [f,test s.base true])⟩

def Code.gen (i : Nat) : Cursor → Code → Piece
  | s,.done => ⟨s,[],[],fun _ _ => []⟩
  | s,.call rev fixed more =>
    let a := s.single i rev fixed
    a.seq (more.gen i a.next)
  | s,.guard cap yes more =>
    let a := s.choose i cap (yes.gen i s.enter)
    a.seq (more.gen i a.next)

def inputVars : Vars := versions 0 ++ [("x0_i",.int),("x0_x",.int)]
def inputs (q : Shape) : Facts :=
  [array 0 q.n,array 1 q.m,word 64 (.iv 2),word 8 (.iv 3)]
def entry (q : Shape) (l : Nat) := inputs q ++ [less 2 l]

def posts (q : Shape) (vs : Vars) (hs : Facts) (site dst : Nat) :=
  [row "fill" site "postcondition" 1 vs hs (lengthEq dst q.sizeP),
   row "fill" site "postcondition" 2 vs hs (lengthEq (dst+1) q.sizeQ)]

def guardedVars : Vars := inputVars ++ [("t0_0",.flag)]
def branchStart (q : Shape) (l : Nat) := inputs q ++ [guardFact 4 2 l]
def branch : Cursor := ⟨0,5,2,1,1⟩

def initVars : Vars := inputVars ++ [("x0_n",.int)]
def setup (q : Shape) (l : Nat) := entry q l ++ asNum 4 (.iv 2)
def cutVars : Vars := initVars ++ versions 1 ++ [("x1_n",.int),("t0_0",.flag)]
def cut (q : Shape) (l v : Nat) (flag : Bool) : Facts :=
  setup q l ++ [array 5 q.n,array 6 q.m,word 64 (.iv 7),less 7 v,
    .flagEq (.fv 8) (.flagGt (.iv 7) (.num 0)),test 8 flag]
def loopVars : Vars := cutVars ++ [ArrayCall.temp 1,("x2_n",.int)]
def body (q : Shape) (l v d : Nat) :=
  cut q l v true ++ asNum 9 (dec 7 d) ++ asNum 10 (.iv 9)
def loop : Cursor := ⟨5,11,5,2,2⟩

def recStart (q : Shape) (l : Nat) := entry q l ++ [.flagEq (.fv 4) (.flagGt (.iv 2) (.num 0))]
def recTest (q : Shape) (l : Nat) := recStart q l ++ [test 4 true]
def recVars : Vars := guardedVars ++ [("x0_j",.int)]
def recur : Cursor := ⟨0,6,3,1,1⟩
def resumed (q : Shape) (r u : Nat) : Facts :=
  [array u q.n,.eq (.len (.bv u)) (.len (.bv r)),
   array (u+1) q.m,.eq (.len (.bv (u+1))) (.len (.bv (r+1))),
   lengthEq u q.sizeP,lengthEq (u+1) q.sizeQ,
   .bytesEq (.bv (u+2)) (.bv u),.bytesEq (.bv (u+3)) (.bv (u+1))]

def Shape.goals (q : Shape) : List Row :=
  match q.form with
  | .branch l =>
    let b := q.code.gen 2 branch
    let hs := branchStart q l
    b.emit guardedVars (hs ++ [test 4 true]) ++
      posts q (guardedVars ++ b.vars ++ versions b.next.ver)
        (hs ++ join 4 0 b.next.root b.next.base b.facts) b.next.site b.next.base
  | .loop l v d =>
    let b := q.code.gen 10 loop
    let hs := body q l v d
    let vs := loopVars ++ b.vars
    let after := hs ++ b.facts
    [row "fill" 1 "invariant_entry" 1 initVars (setup q l) (less 4 v),
     row "fill" 1 "invariant_preserved" 1 vs after (less 10 v),
     row "fill" 1 "termination" 1 vs (after ++ [less 10 v]) (rank 7 10),
     row "fill" 3 "overflow" 1 cutVars (cut q l v true) (word 64 (dec 7 d))] ++
    b.emit loopVars hs ++ posts q cutVars (cut q l v false) b.next.site 5
  | .recur l d =>
    let b := q.code.gen 5 recur
    let sub := asNum 5 (dec 2 d)
    let hs := recTest q l ++ sub
    let vs := recVars ++ b.vars
    let u := b.next.base
    let j := b.next.site
    [row "fill" 2 "overflow" 1 guardedVars (recTest q l) (word 64 (dec 2 d))] ++
    b.emit recVars hs ++
    [row "fill" j "precondition" 1 vs (hs ++ b.facts) (less 5 l),
     row "fill" j "termination" 1 vs (hs ++ b.facts) (rank 2 5)] ++
    posts q (vs ++ replies j .bytes ++ versions b.next.ver ++ versions (b.next.ver+1))
      (recStart q l ++ join 4 0 (u+2) (u+4) (sub ++ b.facts ++ resumed q b.next.root u))
      (j+1) (u+4)

structure Matches (q : Shape) (v : Inventory) : Prop where
  raw : q.goals = v.rows
  printed : v.checked = true

end Makoto.S1.Multi
