import ChainSyntax
import CrossAccess

/-! Regenerate the helper checks and all nine caller rows per successful
allocation. The two replies are ordered by formal, whereas the fresh
array versions at both writeback and join are ordered by caller slot. -/
namespace Makoto.S1.Chain
open Projection
open Cross (Vars Facts test someTest lengthEq array less asNum dec rank bounds part required)

def positive (r : Nat) : E .prop := .gt (.len (.bv r)) (.num 0)
def helper : List Row :=
  let vs : Vars := [("x0_a",.bytes),("x0_b",.bytes),("x0_c",.bytes),("x0_z",.int)]
  let hs := [sliceWF (.bv 0),sliceWF (.bv 1),sliceWF (.bv 2),word 8 (.iv 3),
             positive 0,positive 1,positive 2]
  let first := hs ++ asNum 4 (.num 0) ++ [.lt (.iv 4) (.len (.bv 0))]
  let second := first ++ asNum 5 (.num 0) ++ [.lt (.iv 5) (.len (.bv 1)),
    .eq (.iv 6) (.get (.bv 1) (.iv 5)),word 8 (.iv 6),
    .bytesEq (.bv 7) (.update (.bv 0) (.iv 4) (.iv 6)),sliceWF (.bv 7)]
  [row "put" 0 "bounds" 1 vs hs (.lt (.num 0) (.len (.bv 0))),
   row "put" 1 "bounds" 1 (vs ++ [ArrayCall.temp 0]) first (.lt (.num 0) (.len (.bv 1))),
   row "put" 4 "bounds" 1
     (vs ++ [ArrayCall.temp 0,ArrayCall.temp 1,ArrayCall.temp 2,("x1_a",.bytes)]) second
     (.lt (.num 0) (.len (.bv 2)))]

structure Cursor where
  root : Nat → Nat
  ver : Nat → Nat
  idx : Nat
  base : Nat
  site : Nat
  temp : Nat
  shadow : Nat

def version (i v : Nat) : Decl :=
  ("x" ++ toString v ++ (match i with | 0 => "_p" | 1 => "_q" | _ => "_r"),.bytes)

def versions (v : Nat → Nat) : Vars := [version 0 (v 0),version 1 (v 1),version 2 (v 2)]

def Cursor.grantVars (s : Cursor) : Vars :=
  [("cr" ++ toString s.site,.opt),("t" ++ toString s.temp ++ "_0",.opt),
   ("x0" ++ (if s.shadow = 0 then "" else "s" ++ toString s.shadow) ++ "_z",.int)]

def Cursor.alloc (s : Cursor) : Facts :=
  [.every (.imp (.optEq (.ov s.base) (.present .bound)) (word 8 .bound)),
   .payload (.ov s.base) (.iv 4),.optEq (.ov (s.base+1)) (.ov s.base)]

def Cursor.grant (s : Cursor) : Facts :=
  s.alloc ++ [someTest (s.base+1) true] ++ Cross.unpack s.base

def Cursor.ranges (s : Cursor) (g : Call) : Facts :=
  bounds (s.root g.a) (s.base+3) (.iv s.idx) (.num g.hiA) ++
  bounds (s.root g.b) (s.base+5) (.iv s.idx) (.num g.hiB) ++
  bounds (s.root g.c) (s.base+7) (.iv s.idx) (.num g.hiC)

def tests (site i r hi : Nat) (vs : Vars) (hs : Facts) : List Row :=
  [row "fill" site "bounds" 1 vs hs (.le (.iv i) (.num hi)),
   row "fill" site "bounds" 2 vs hs (.le (.num hi) (.len (.bv r)))]

def Cursor.rows (s : Cursor) (g : Call) (vars : Vars) (facts : Facts) : List Row :=
  let v := vars ++ s.grantVars
  let v₁ := v ++ [ArrayCall.temp (s.temp+1),ArrayCall.temp (s.temp+2)]
  let v₂ := v₁ ++ [ArrayCall.temp (s.temp+3),ArrayCall.temp (s.temp+4)]
  let v₃ := v₂ ++ [ArrayCall.temp (s.temp+5),ArrayCall.temp (s.temp+6)]
  let hs := facts ++ s.grant
  let hs₁ := hs ++ bounds (s.root g.a) (s.base+3) (.iv s.idx) (.num g.hiA)
  let hs₂ := hs₁ ++ bounds (s.root g.b) (s.base+5) (.iv s.idx) (.num g.hiB)
  let ready := hs ++ s.ranges g
  tests (s.site+2) s.idx (s.root g.a) g.hiA v hs ++
  tests (s.site+3) s.idx (s.root g.b) g.hiB v₁ hs₁ ++
  tests (s.site+4) s.idx (s.root g.c) g.hiC v₂ hs₂ ++
  [row "fill" (s.site+5) "precondition" 1 v₃ ready (required (s.root g.a) (s.base+3)),
   row "fill" (s.site+5) "precondition" 2 v₃ ready (required (s.root g.b) (s.base+5)),
   row "fill" (s.site+5) "precondition" 3 v₃ ready (required (s.root g.c) (s.base+7))]

def Call.left (g : Call) (u : Nat) := if g.a < g.c then u else u+1
def Call.right (g : Call) (u : Nat) := if g.a < g.c then u+1 else u

def Cursor.next (s : Cursor) (g : Call) : Cursor :=
  ⟨fun i => if i = g.a then g.left (s.base+13) else
      if i = g.c then g.right (s.base+13) else s.root i,
   fun i => if i = g.a ∨ i = g.c then s.ver i + 2 else s.ver i,
   s.idx,s.base+15,s.site+6,s.temp+7,s.shadow+1⟩

def Cursor.outVars (s : Cursor) (g : Call) : Vars :=
  let pair := fun v =>
    let a := version g.a (s.ver g.a + v)
    let c := version g.c (s.ver g.c + v)
    if g.a < g.c then [a,c] else [c,a]
  s.grantVars ++ (List.range 6).map (fun i => ArrayCall.temp (s.temp+1+i)) ++
    [Cross.reply (s.site+5),("cw" ++ toString (s.site+5) ++ "_1",.bytes)] ++ pair 1 ++ pair 2

def putBack (r a u d : Nat) : E .prop :=
  .bytesEq (.bv d) (.splice (.bv r) (.iv a) (.iv (a+1)) (.bv u))

def Cursor.restoreFacts (s : Cursor) (g : Call) : Facts :=
  let u := s.base
  [sliceWF (.bv (u+9)),.eq (.len (.bv (u+9))) (.len (part (s.root g.a) (u+3))),
   sliceWF (.bv (u+10)),.eq (.len (.bv (u+10))) (.len (part (s.root g.c) (u+7))),
   .eq (.len (.bv (u+9))) (.sub (.iv (u+4)) (.iv (u+3))),
   .eq (.len (.bv (u+10))) (.sub (.iv (u+8)) (.iv (u+7))),
   putBack (s.root g.a) (u+3) (u+9) (g.left (u+11)),
   putBack (s.root g.c) (u+7) (u+10) (g.right (u+11))]

def edges (yes no : E .prop) (facts : Facts) : Facts :=
  [.or yes no] ++ facts.map (E.imp yes)

def chooseRoot (yes no : E .prop) (old new dst : Nat) : Facts :=
  [.imp yes (.bytesEq (.bv dst) (.bv new)),.imp no (.bytesEq (.bv dst) (.bv old))]

def Cursor.after (s : Cursor) (g : Call) : Facts :=
  let y := someTest (s.base+1) true
  let n := someTest (s.base+1) false
  let a := chooseRoot y n (s.root g.a) (g.left (s.base+11)) (g.left (s.base+13))
  let c := chooseRoot y n (s.root g.c) (g.right (s.base+11)) (g.right (s.base+13))
  s.alloc ++ edges y n (Cross.unpack s.base ++ s.ranges g ++ s.restoreFacts g) ++
    if g.a < g.c then a ++ c else c ++ a

def Cursor.last (s : Cursor) (cs : List Call) := cs.foldl Cursor.next s

def cursorVars : Cursor → List Call → Vars
  | _,[] => []
  | s,g::gs => s.outVars g ++ cursorVars (s.next g) gs

def traceFacts : Cursor → List Call → Facts
  | _,[] => []
  | s,g::gs => s.after g ++ traceFacts (s.next g) gs

def emit : Cursor → List Call → Vars → Facts → List Row
  | _,[],_,_ => []
  | s,g::gs,vs,hs => s.rows g vs hs ++ emit (s.next g) gs (vs ++ s.outVars g) (hs ++ s.after g)

end Makoto.S1.Chain
