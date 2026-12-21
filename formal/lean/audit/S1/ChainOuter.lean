import ChainGoals

/-! Place the entire mixed sequence between the outer guard and the join,
loop cut or recursive call, retaining every earlier switch in later rows. -/
namespace Makoto.S1.Chain
open Projection
open Cross (Vars Facts test someTest lengthEq array less asNum dec rank bounds part required)

def inputs (q : Shape) : Facts :=
  [array 0 q.n,array 1 q.m,array 2 q.r,word 64 (.iv 3),word 8 (.iv 4)]
def inputVars : Vars := versions (fun _ => 0) ++ [("x0_i",.int),("x0_x",.int)]
def entry (q : Shape) (l : Nat) := inputs q ++ [less 3 l]

def posts (q : Shape) (vs : Vars) (hs : Facts) (j d : Nat) :=
  [row "fill" j "postcondition" 1 vs hs (lengthEq d q.sizeP),
   row "fill" j "postcondition" 2 vs hs (lengthEq (d+1) q.sizeQ),
   row "fill" j "postcondition" 3 vs hs (lengthEq (d+2) q.sizeR)]

def joined (rs : Nat → Nat) (dst : Nat) (facts : Facts) :=
  let y := test 5 true
  let n := test 5 false
  edges y n facts ++ chooseRoot y n 0 (rs 0) dst ++
    chooseRoot y n 1 (rs 1) (dst+1) ++ chooseRoot y n 2 (rs 2) (dst+2)

def branch : Cursor := ⟨id,fun _ => 0,3,6,2,1,0⟩
def guardedVars : Vars := inputVars ++ [("t0_0",.flag)]
def branchStart (q : Shape) (l : Nat) :=
  inputs q ++ [.flagEq (.fv 5) (.flagLt (.iv 3) (.num l))]

def loop : Cursor := ⟨fun i => 6+i,fun _ => 1,12,13,5,2,0⟩
def initVars : Vars := inputVars ++ [("x0_n",.int)]
def setup (q : Shape) (l : Nat) := entry q l ++ asNum 5 (.iv 3)
def cutVars : Vars := initVars ++ versions (fun _ => 1) ++ [("x1_n",.int),("t0_0",.flag)]
def cut (q : Shape) (l v : Nat) (flag : Bool) : Facts :=
  setup q l ++ [array 6 q.n,array 7 q.m,array 8 q.r,word 64 (.iv 9),less 9 v,
    .flagEq (.fv 10) (.flagGt (.iv 9) (.num 0)),test 10 flag]
def loopVars : Vars := cutVars ++ [ArrayCall.temp 1,("x2_n",.int)]
def body (q : Shape) (l v d : Nat) :=
  cut q l v true ++ asNum 11 (dec 9 d) ++ asNum 12 (.iv 11)

def recur : Cursor := ⟨id,fun _ => 0,6,7,3,1,0⟩
def recStart (q : Shape) (l : Nat) :=
  entry q l ++ [.flagEq (.fv 5) (.flagGt (.iv 3) (.num 0))]
def recTest (q : Shape) (l : Nat) := recStart q l ++ [test 5 true]
def recVars : Vars := guardedVars ++ [("x0_j",.int)]

def resumed (q : Shape) (rs : Nat → Nat) (u : Nat) : Facts :=
  [array u q.n,.eq (.len (.bv u)) (.len (.bv (rs 0))),
   array (u+1) q.m,.eq (.len (.bv (u+1))) (.len (.bv (rs 1))),
   array (u+2) q.r,.eq (.len (.bv (u+2))) (.len (.bv (rs 2))),
   lengthEq u q.sizeP,lengthEq (u+1) q.sizeQ,lengthEq (u+2) q.sizeR,
   .bytesEq (.bv (u+3)) (.bv u),.bytesEq (.bv (u+4)) (.bv (u+1)),
   .bytesEq (.bv (u+5)) (.bv (u+2))]

def Shape.caller (q : Shape) : List Row :=
  match q.form with
  | .branch l =>
    let s := branch.last q.calls
    let hs := branchStart q l
    emit branch q.calls guardedVars (hs ++ [test 5 true]) ++
      posts q (guardedVars ++ cursorVars branch q.calls ++ versions (fun i => s.ver i+1))
        (hs ++ joined s.root s.base (traceFacts branch q.calls)) s.site s.base
  | .loop l v d =>
    let hs := body q l v d
    let vs := loopVars ++ cursorVars loop q.calls
    let after := hs ++ traceFacts loop q.calls
    [row "fill" 1 "invariant_entry" 1 initVars (setup q l) (less 5 v),
     row "fill" 1 "invariant_preserved" 1 vs after (less 12 v),
     row "fill" 1 "termination" 1 vs (after ++ [less 12 v]) (rank 9 12),
     row "fill" 3 "overflow" 1 cutVars (cut q l v true) (word 64 (dec 9 d))] ++
    emit loop q.calls loopVars hs ++ posts q cutVars (cut q l v false) (loop.last q.calls).site 6
  | .recur l d =>
    let s := recur.last q.calls
    let sub := asNum 6 (dec 3 d)
    let hs := recTest q l ++ sub
    let vs := recVars ++ cursorVars recur q.calls
    let after := hs ++ traceFacts recur q.calls
    let u := s.base
    let j := s.site
    let replies := (List.range 3).map fun i => ("cw" ++ toString j ++ "_" ++ toString i,Kind.bytes)
    [row "fill" 2 "overflow" 1 guardedVars (recTest q l) (word 64 (dec 3 d))] ++
    emit recur q.calls recVars hs ++
    [row "fill" j "precondition" 1 vs after (less 6 l),
     row "fill" j "termination" 1 vs after (rank 3 6)] ++
    posts q (vs ++ replies ++ versions (fun i => s.ver i+1) ++ versions (fun i => s.ver i+2))
      (recStart q l ++ joined (fun i => u+3+i) (u+6)
        (sub ++ traceFacts recur q.calls ++ resumed q s.root u)) (j+1) (u+6)

def Shape.goals (q : Shape) := helper ++ q.caller

structure Matches (q : Shape) (v : Inventory) : Prop where
  raw : q.goals = v.rows
  printed : v.checked = true

end Makoto.S1.Chain
