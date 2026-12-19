import CrossSafe
import ArrayGoals

/-! The mixed helper site is reached under a guard and possibly a
successful allocation. The later invariant, descent or postcondition
uses the version produced by the join, including the no-allocation arm. -/
namespace Makoto.S1.Cross
open Projection
abbrev Facts := List (E .prop)
abbrev Vars := List Decl

def test (i : Nat) (b : Bool) : E .prop := .flagEq (.fv i) (.flag b)
def someTest (i : Nat) (b : Bool) : E .prop := .flagEq (.isSome (.ov i)) (.flag b)
def lengthEq (i n : Nat) : E .prop := .eq (.len (.bv i)) (.num n)
def array (i n : Nat) : E .prop := .and (lengthEq i n) (elements (.bv i) (.num n))
def asNum (i : Nat) (value : E .int) : Facts := [.eq (.iv i) value,word 64 (.iv i)]
def less (i k : Nat) : E .prop := .le (.iv i) (.num k)
def dec (i d : Nat) : E .int := .sub (.iv i) (.num d)
def rank (i j : Nat) : E .prop := .and (.le (.num 0) (.iv i)) (.lt (.iv j) (.iv i))
def version (v : Nat) : Decl := ("x" ++ toString v ++ "_p",.bytes)
def reply (site : Nat) : Decl := ("cw" ++ toString site ++ "_0",.bytes)

def joinFacts (yes no : E .prop) (facts : Facts) (dst new old : Nat) : Facts :=
  [.or yes no] ++ (facts ++ [E.bytesEq (.bv dst) (.bv new)]).map (E.imp yes) ++
    [.imp no (.bytesEq (.bv dst) (.bv old))]

structure Block where
  root : Nat
  index : Nat
  base : Nat
  site : Nat
  temp : Nat
  ver : Nat
  vars : Vars
  facts : Facts

def alloc (i : Nat) : Facts :=
  [.every (.imp (.optEq (.ov i) (.present .bound)) (word 8 .bound)),
   .payload (.ov i) (.iv 2),.optEq (.ov (i+1)) (.ov i)]

def unpack (i : Nat) : Facts :=
  [.optEq (.ov (i+1)) (.present (.iv (i+2))),word 8 (.iv (i+2))]

def Block.offset (b : Block) (box : Bool) := b.base + if box then 3 else 0
def Block.beginSite (b : Block) (box : Bool) := b.site + if box then 2 else 0
def Block.startVars (b : Block) (box : Bool) : Vars :=
  b.vars ++ if box then [("cr" ++ toString b.site,.opt),
    ("t" ++ toString b.temp ++ "_0",.opt),("x0_z",.int)] else []

def Block.start (b : Block) (box : Bool) : Facts :=
  b.facts ++ if box then alloc b.base ++ [someTest (b.base+1) true] ++ unpack b.base else []

def add (i amount : Nat) : E .int := .add (.iv i) (.num amount)

def bounds (root dst : Nat) (lo hi : E .int) : Facts :=
  asNum dst lo ++ asNum (dst+1) hi ++
    [.le (.iv dst) (.iv (dst+1)),.le (.iv (dst+1)) (.len (.bv root))]

def firstRange (b : Block) (a : Nat) :=
  bounds b.root (a+1) (.iv b.index) (.iv a)

def secondRange (b : Block) (a hi : Nat) :=
  bounds b.root (a+4) (.iv (a+3)) (.num hi)

def part (root dst : Nat) : E .bytes := .slice (.bv root) (.iv dst) (.iv (dst+1))
def required (root dst : Nat) : E .prop := .gt (.len (part root dst)) (.num 0)

def apart (a : Nat) : E .prop :=
  ArrayCall.apartTerm [.range (a+1) (a+2)] [.range (a+4) (a+5)]

def Block.locals (b : Block) (q : Shape) : Facts :=
  let a := b.offset q.boxed
  asNum a (add b.index q.first) ++ firstRange b a ++
    asNum (a+3) (add b.index q.gap) ++ secondRange b a q.hi

def Block.rows (b : Block) (q : Shape) : List Row :=
  let a := b.offset q.boxed
  let j := b.beginSite q.boxed
  let t := b.temp + if q.boxed then 1 else 0
  let vars := b.startVars q.boxed
  let vs₁ := vars ++ [ArrayCall.temp t]
  let vs₂ := vs₁ ++ [ArrayCall.temp (t+1),ArrayCall.temp (t+2)]
  let vs₃ := vs₂ ++ [ArrayCall.temp (t+3)]
  let vs₄ := vs₃ ++ [ArrayCall.temp (t+4),ArrayCall.temp (t+5)]
  let hs := b.start q.boxed
  let hs₁ := hs ++ asNum a (add b.index q.first)
  let hs₂ := hs₁ ++ firstRange b a
  let hs₃ := hs₂ ++ asNum (a+3) (add b.index q.gap)
  let hs₄ := hs ++ b.locals q
  [row "fill" j "overflow" 1 vars hs (word 64 (add b.index q.first)),
   row "fill" (j+1) "bounds" 1 vs₁ hs₁ (.le (.iv b.index) (.iv a)),
   row "fill" (j+1) "bounds" 2 vs₁ hs₁ (.le (.iv a) (.len (.bv b.root))),
   row "fill" (j+2) "overflow" 1 vs₂ hs₂ (word 64 (add b.index q.gap)),
   row "fill" (j+3) "bounds" 1 vs₃ hs₃ (.le (.iv (a+3)) (.num q.hi)),
   row "fill" (j+3) "bounds" 2 vs₃ hs₃ (.le (.num q.hi) (.len (.bv b.root))),
   row "fill" (j+4) "disjoint" 1 vs₄ hs₄ (apart a),
   row "fill" (j+4) "precondition" 1 vs₄ hs₄ (required b.root (a+1)),
   row "fill" (j+4) "precondition" 2 vs₄ hs₄ (required b.root (a+4))]

def restored (r a : Nat) : Facts :=
  [sliceWF (.bv (a+6)),
   .eq (.len (.bv (a+6))) (.len (part r (a+1))),
   .eq (.len (.bv (a+6))) (.sub (.iv (a+2)) (.iv (a+1))),
   .bytesEq (.bv (a+7)) (.splice (.bv r) (.iv (a+1)) (.iv (a+2)) (.bv (a+6)))]

def Block.last (b : Block) (box : Bool) := b.offset box + if box then 8 else 7
def Block.afterVars (b : Block) (box : Bool) : Vars :=
  let t := b.temp + if box then 1 else 0
  b.startVars box ++ (List.range 6).map (fun i => ArrayCall.temp (t+i)) ++
    [reply (b.beginSite box + 4),version b.ver] ++ if box then [version (b.ver+1)] else []

def Block.after (b : Block) (q : Shape) : Facts :=
  let a := b.offset q.boxed
  let returned := b.locals q ++ restored b.root a
  if q.boxed then
    alloc b.base ++ joinFacts (someTest (b.base+1) true) (someTest (b.base+1) false)
      (unpack b.base ++ returned) (a+8) (a+7) b.root
  else returned

def inputVars : Vars := [("x0_p",.bytes),("x0_i",.int),("x0_x",.int)]
def inputs (n : Nat) : Facts := [array 0 n,word 64 (.iv 1),word 8 (.iv 2)]
def entry (n lim : Nat) := inputs n ++ [less 1 lim]
def guardedVars : Vars := inputVars ++ [("t0_0",.flag)]
def branchStart (n l : Nat) := inputs n ++ [.flagEq (.fv 3) (.flagLt (.iv 1) (.num l))]
def branch (n l : Nat) : Block :=
  ⟨0,1,4,2,1,1,guardedVars,branchStart n l ++ [test 3 true]⟩

def initVars : Vars := inputVars ++ [("x0_n",.int)]
def setup (n l : Nat) := entry n l ++ asNum 3 (.iv 1)
def cutVars : Vars := initVars ++ [version 1,("x1_n",.int),("t0_0",.flag)]
def cut (n l v : Nat) (flag : Bool) : Facts :=
  setup n l ++ [array 4 n,word 64 (.iv 5),less 5 v,
    .flagEq (.fv 6) (.flagGt (.iv 5) (.num 0)),test 6 flag]

def loop (n l v d : Nat) : Block :=
  ⟨4,8,9,5,2,2,cutVars ++ [ArrayCall.temp 1,("x2_n",.int)],
   cut n l v true ++ asNum 7 (dec 5 d) ++ asNum 8 (.iv 7)⟩

def recStart (n l : Nat) := entry n l ++ [.flagEq (.fv 3) (.flagGt (.iv 1) (.num 0))]
def recTest (n l : Nat) := recStart n l ++ [test 3 true]
def recur (n l d : Nat) : Block :=
  ⟨0,4,5,3,1,1,guardedVars ++ [("x0_j",.int)],recTest n l ++ asNum 4 (dec 1 d)⟩

def resumed (q : Shape) (r : Nat) : Facts :=
  [array (r+1) q.n,.eq (.len (.bv (r+1))) (.len (.bv r)),lengthEq (r+1) q.size,
   .bytesEq (.bv (r+2)) (.bv (r+1))]

def Shape.caller (q : Shape) : List Row :=
  match q.form with
  | .branch l =>
    let b := branch q.n l
    let r := b.last q.boxed
    b.rows q ++ [row "fill" (q.callSite+1) "postcondition" 1
      (b.afterVars q.boxed ++ [version (if q.boxed then 3 else 2)])
      (branchStart q.n l ++ joinFacts (test 3 true) (test 3 false) (b.after q) (r+1) r 0)
      (lengthEq (r+1) q.size)]
  | .loop l v d =>
    let b := loop q.n l v d
    let vs := b.afterVars q.boxed
    let after := b.facts ++ b.after q
    [row "fill" 1 "invariant_entry" 1 initVars (setup q.n l) (less 3 v),
     row "fill" 1 "invariant_preserved" 1 vs after (less 8 v),
     row "fill" 1 "termination" 1 vs (after ++ [less 8 v]) (rank 5 8),
     row "fill" 3 "overflow" 1 cutVars (cut q.n l v true) (word 64 (dec 5 d))] ++
    b.rows q ++ [row "fill" (q.callSite+1) "postcondition" 1 cutVars (cut q.n l v false)
      (lengthEq 4 q.size)]
  | .recur l d =>
    let b := recur q.n l d
    let r := b.last q.boxed
    let vs := b.afterVars q.boxed
    let after := b.facts ++ b.after q
    [row "fill" 2 "overflow" 1 guardedVars (recTest q.n l) (word 64 (dec 1 d))] ++
    b.rows q ++
    [row "fill" (q.callSite+1) "precondition" 1 vs after (less 4 l),
     row "fill" (q.callSite+1) "termination" 1 vs after (rank 1 4),
     row "fill" (q.callSite+2) "postcondition" 1
       (vs ++ [reply (q.callSite+1),version (if q.boxed then 3 else 2),
               version (if q.boxed then 4 else 3)])
       (recStart q.n l ++ joinFacts (test 3 true) (test 3 false)
         (asNum 4 (dec 1 d) ++ b.after q ++ resumed q r) (r+3) (r+2) 0)
       (lengthEq (r+3) q.size)]

def Shape.goals (q : Shape) := (q.arg q.dst).helper ++ q.caller

structure Matches (q : Shape) (v : Inventory) : Prop where
  raw : q.goals = v.rows
  printed : v.checked = true

end Makoto.S1.Cross
