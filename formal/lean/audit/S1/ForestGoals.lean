import MultiLayout
import ForestDecodePlans
import ChainFacts

/-! Build each checked lower and upper bound in evaluation order. An
argument has two arithmetic temporaries and two fresh range aliases.
The two mutable writebacks are versioned in caller-root order. -/
namespace Makoto.S1.Forest
open Projection
open Cross (Vars Facts test someTest asNum add bounds part required)
open Chain (edges chooseRoot putBack)

structure Cursor where
  root : Nat → Nat
  ver : Nat → Nat
  base : Nat
  site : Nat
  temp : Nat
  shadow : Nat

structure Piece where
  next : Cursor
  vars : Vars
  facts : Facts
  emit : Vars → Facts → List Row

def Piece.seq (a b : Piece) : Piece :=
  ⟨b.next,a.vars ++ b.vars,a.facts ++ b.facts,
    fun vs hs => a.emit vs hs ++ b.emit (vs ++ a.vars) (hs ++ a.facts)⟩

def version (i v : Nat) : Decl := ("x" ++ toString v ++ "_p" ++ toString i,.bytes)

def Arg.facts (a : Arg) (i r u : Nat) : Facts :=
  asNum u (add i a.lo) ++ asNum (u+1) (add i a.hi) ++
    bounds r (u+2) (.iv u) (.iv (u+1))

def Arg.rows (a : Arg) (i r u t j : Nat) (vs : Vars) (hs : Facts) : List Row :=
  let v := vs ++ [ArrayCall.temp t]
  let w := v ++ [ArrayCall.temp (t+1)]
  let h := hs ++ asNum u (add i a.lo)
  let h' := h ++ asNum (u+1) (add i a.hi)
  [row "fill" j "overflow" 1 vs hs (word 64 (add i a.lo)),
   row "fill" (j+1) "overflow" 1 v h (word 64 (add i a.hi)),
   row "fill" (j+2) "bounds" 1 w h' (.le (.iv u) (.iv (u+1))),
   row "fill" (j+2) "bounds" 2 w h' (.le (.iv (u+1)) (.len (.bv r)))]

def Cursor.alloc (s : Cursor) (n : Nat) : Facts :=
  [.every (.imp (.optEq (.ov s.base) (.present .bound)) (word 8 .bound)),
   .payload (.ov s.base) (.iv (n+1)),.optEq (.ov (s.base+1)) (.ov s.base)]

def Cursor.grant (s : Cursor) (n : Nat) : Facts :=
  s.alloc n ++ [someTest (s.base+1) true] ++ Cross.unpack s.base

def Cursor.ranges (s : Cursor) (i : Nat) (g : Call) : Facts :=
  g.a.facts i (s.root g.a.root) (s.base+3) ++
  g.b.facts i (s.root g.b.root) (s.base+7) ++
  g.c.facts i (s.root g.c.root) (s.base+11)

def Cursor.names (s : Cursor) (count : Nat) : Vars :=
  Chain.Cursor.grantVars ⟨s.root,s.ver,0,s.base,s.site,s.temp,s.shadow⟩ ++
    (List.range count).map (fun i => ArrayCall.temp (s.temp+1+i))

def Cursor.rows (s : Cursor) (n i : Nat) (g : Call) (vs : Vars) (hs : Facts) : List Row :=
  let a := s.root g.a.root
  let b := s.root g.b.root
  let c := s.root g.c.root
  let u := s.base
  let h := hs ++ s.grant n
  let h₁ := h ++ g.a.facts i a (u+3)
  let h₂ := h₁ ++ g.b.facts i b (u+7)
  let ready := h ++ s.ranges i g
  let vars := vs ++ s.names 12
  g.a.rows i a (u+3) (s.temp+1) (s.site+2) (vs ++ s.names 0) h ++
  g.b.rows i b (u+7) (s.temp+5) (s.site+5) (vs ++ s.names 4) h₁ ++
  g.c.rows i c (u+11) (s.temp+9) (s.site+8) (vs ++ s.names 8) h₂ ++
  [row "fill" (s.site+11) "precondition" 1 vars ready (required a (u+5)),
   row "fill" (s.site+11) "precondition" 2 vars ready (required b (u+9)),
   row "fill" (s.site+11) "precondition" 3 vars ready (required c (u+13))]

def Call.left (g : Call) (j : Nat) := if g.a.root < g.c.root then j else j+1
def Call.right (g : Call) (j : Nat) := if g.a.root < g.c.root then j+1 else j

def Cursor.restore (s : Cursor) (g : Call) : Facts :=
  let u := s.base
  [sliceWF (.bv (u+15)),.eq (.len (.bv (u+15))) (.len (part (s.root g.a.root) (u+5))),
   sliceWF (.bv (u+16)),.eq (.len (.bv (u+16))) (.len (part (s.root g.c.root) (u+13))),
   .eq (.len (.bv (u+15))) (.sub (.iv (u+6)) (.iv (u+5))),
   .eq (.len (.bv (u+16))) (.sub (.iv (u+14)) (.iv (u+13))),
   putBack (s.root g.a.root) (u+5) (u+15) (g.left (u+17)),
   putBack (s.root g.c.root) (u+13) (u+16) (g.right (u+17))]

def Cursor.after (s : Cursor) (n i : Nat) (g : Call) : Facts :=
  let y := someTest (s.base+1) true
  let z := someTest (s.base+1) false
  let a := chooseRoot y z (s.root g.a.root) (g.left (s.base+17)) (g.left (s.base+19))
  let c := chooseRoot y z (s.root g.c.root) (g.right (s.base+17)) (g.right (s.base+19))
  s.alloc n ++ edges y z (Cross.unpack s.base ++ s.ranges i g ++ s.restore g) ++
    if g.a.root < g.c.root then a ++ c else c ++ a

def Cursor.step (s : Cursor) (g : Call) : Cursor :=
  ⟨fun j => if j = g.a.root then g.left (s.base+19) else
      if j = g.c.root then g.right (s.base+19) else s.root j,
   fun j => if j = g.a.root ∨ j = g.c.root then s.ver j + 2 else s.ver j,
   s.base+21,s.site+12,s.temp+13,s.shadow+1⟩

def Cursor.single (s : Cursor) (n i : Nat) (g : Call) : Piece :=
  let pair := fun v =>
    let a := version g.a.root (s.ver g.a.root + v)
    let c := version g.c.root (s.ver g.c.root + v)
    if g.a.root < g.c.root then [a,c] else [c,a]
  ⟨s.step g,s.names 12 ++ Multi.replies (s.site+11) .bytes ++ pair 1 ++ pair 2,
    s.after n i g,s.rows n i g⟩

end Makoto.S1.Forest
