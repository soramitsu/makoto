import DynamicSyntax
import ProjectionRangeProof

/-! Reconstruct the rules-2 inventory for a checked index or suffix
loan. Loop-cut roots and the values consumed by the recursive call
are distinct from the originals. No row mentions an assumed value
for a mutable result whose helper has no postcondition. -/
namespace Makoto.S1.Dynamic
open Projection

abbrev Props := List (E .prop)
abbrev Vars := List Decl

def Mode.helper : Mode → List Row
  | .element => []
  | .slice _ pos =>
    [row "put" 0 "bounds" 1 [("x0_a",.bytes)] [sliceWF (.bv 0),.gt (.len (.bv 0)) (.num 0)]
      (.lt (.num pos) (.len (.bv 0)))]

structure Site where
  root : Nat
  index : Nat
  slot : Nat
  check : Nat
  loName : String
  hiName : String
  version : String
  vars : Vars
  facts : Props

def Site.start (s : Site) : Props :=
  [.eq (.iv s.slot) (.iv s.index),word 64 (.iv s.slot)]

def Site.ends (s : Site) (hi : Nat) : Props :=
  s.start ++ [.eq (.iv (s.slot+1)) (.num hi),word 64 (.iv (s.slot+1)),
    .le (.iv s.slot) (.iv (s.slot+1)),.le (.iv (s.slot+1)) (.len (.bv s.root))]

def Site.part (s : Site) : E .bytes :=
  .slice (.bv s.root) (.iv s.slot) (.iv (s.slot+1))

def Site.bounds (s : Site) : Mode → List Row
  | .element =>
    [row "fill" s.check "bounds" 1 s.vars s.facts (.lt (.iv s.index) (.len (.bv s.root)))]
  | .slice hi _ =>
    [row "fill" s.check "bounds" 1 s.vars s.facts (.le (.iv s.index) (.num hi)),
     row "fill" s.check "bounds" 2 s.vars s.facts (.le (.num hi) (.len (.bv s.root))),
     row "fill" (s.check+1) "precondition" 1
       (s.vars ++ [(s.loName,.int),(s.hiName,.int)]) (s.facts ++ s.ends hi)
       (.gt (.len s.part) (.num 0))]

def Site.after (s : Site) (m : Mode) : Vars :=
  let reply := "cw" ++ toString (s.check+1) ++ "_0"
  s.vars ++ (match m with
    | .element => [(s.loName,.int),(reply,.int)]
    | .slice .. => [(s.loName,.int),(s.hiName,.int),(reply,.bytes)]) ++ [(s.version,.bytes)]

def Site.write (s : Site) : Mode → Props
  | .element =>
    s.start ++ [.lt (.iv s.slot) (.len (.bv s.root)),word 8 (.iv (s.slot+1)),
      .bytesEq (.bv (s.slot+2)) (.listSet (.bv s.root) (.iv s.slot) (.iv (s.slot+1)))]
  | .slice hi _ =>
    let reply := E.bv (s.slot+2)
    s.ends hi ++ [sliceWF reply,.eq (.len reply) (.len s.part),
      .eq (.len reply) (.sub (.iv (s.slot+1)) (.iv s.slot)),
      .bytesEq (.bv (s.slot+3)) (.splice (.bv s.root) (.iv s.slot) (.iv (s.slot+1)) reply)]

def inputVars : Vars := [("x0_p",.bytes),("x0_i",.int)]
def input (n : Nat) : Props := [arrayWF n,word 64 (.iv 1)]
def entry (n limit : Nat) := input n ++ [.le (.iv 1) (.num limit)]

def branch (n limit : Nat) : Site :=
  ⟨0,1,3,2,"t1_0","t2_0","x1_p",inputVars ++ [("t0_0",.flag)],
    input n ++ [.flagEq (.fv 2) (.flagLt (.iv 1) (.num limit)),.flagEq (.fv 2) (.flag true)]⟩

def initVars : Vars := inputVars ++ [("x0_n",.int)]
def init (n limit : Nat) := entry n limit ++ [.eq (.iv 2) (.iv 1),word 64 (.iv 2)]
def cutVars : Vars := initVars ++ [("x1_p",.bytes),("x1_n",.int),("t0_0",.flag)]
def cut (n limit inv : Nat) : Props :=
  init n limit ++
    [.and (.eq (.len (.bv 3)) (.num n)) (elements (.bv 3) (.num n)),word 64 (.iv 4),
     .le (.iv 4) (.num inv),.flagEq (.fv 5) (.flagGt (.iv 4) (.num 0)),.flagEq (.fv 5) (.flag true)]

def diff (i delta : Nat) : E .int := .sub (.iv i) (.num delta)

def loop (n limit inv delta : Nat) : Site :=
  ⟨3,7,8,5,"t2_0","t3_0","x2_p",cutVars ++ [("t1_0",.int),("x2_n",.int)],
    cut n limit inv ++ [.eq (.iv 6) (diff 4 delta),word 64 (.iv 6),
      .eq (.iv 7) (.iv 6),word 64 (.iv 7)]⟩

def testVars : Vars := inputVars ++ [("t0_0",.flag)]
def test (n limit : Nat) := entry n limit ++
  [.flagEq (.fv 2) (.flagGt (.iv 1) (.num 0)),.flagEq (.fv 2) (.flag true)]

def recur (n limit delta : Nat) : Site :=
  ⟨0,3,4,3,"t1_0","t2_0","x1_p",testVars ++ [("x0_j",.int)],
    test n limit ++ [.eq (.iv 3) (diff 1 delta),word 64 (.iv 3)]⟩

def dropRank (old next : Nat) : E .prop := .and (.le (.num 0) (.iv old)) (.lt (.iv next) (.iv old))

def caller (n : Nat) (m : Mode) : Form → List Row
  | .branch l => (branch n l).bounds m
  | .loop l v d =>
    let s := loop n l v d
    let after := s.facts ++ s.write m
    let kept := E.le (.iv 7) (.num v)
    [row "fill" 1 "invariant_entry" 1 initVars (init n l) (.le (.iv 2) (.num v)),
     row "fill" 1 "invariant_preserved" 1 (s.after m) after kept,
     row "fill" 1 "termination" 1 (s.after m) (after ++ [kept]) (dropRank 4 7),
     row "fill" 3 "overflow" 1 cutVars (cut n l v) (word 64 (diff 4 d))] ++ s.bounds m
  | .recur l d =>
    let s := recur n l d
    let after := s.facts ++ s.write m
    [row "fill" 2 "overflow" 1 testVars (test n l) (word 64 (diff 1 d))] ++ s.bounds m ++
    [row "fill" 5 "precondition" 1 (s.after m) after (.le (.iv 3) (.num l)),
     row "fill" 5 "termination" 1 (s.after m) after (dropRank 1 3)]

def Shape.goals (s : Shape) := s.mode.helper ++ caller s.n s.mode s.form

structure Matches (s : Shape) (v : Inventory) : Prop where
  raw : s.goals = v.rows
  printed : v.checked = true

end Makoto.S1.Dynamic
