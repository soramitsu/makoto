import GridDecodePlans
import ForestFlow

/-! Each endpoint has its own operand and checked addition. The
allocation, option match, range aliases and writebacks retain the
individual site and binder order of the two production calls. -/
namespace Makoto.S1.Grid
open Projection
open Cross (Vars Facts test someTest asNum bounds required)
open Forest (Cursor Piece version)
open Chain (edges chooseRoot)

def Index.term (e : Index) (i j : Nat) : E .int := Cross.add (e.base i j) e.offset

def Arg.facts (a : Arg) (i j r u : Nat) : Facts :=
  asNum u (a.lo.term i j) ++ asNum (u+1) (a.hi.term i j) ++
    bounds r (u+2) (.iv u) (.iv (u+1))

def Arg.rows (a : Arg) (i j r u t site : Nat) (vs : Vars) (hs : Facts) : List Row :=
  let v := vs ++ [ArrayCall.temp t]
  let w := v ++ [ArrayCall.temp (t+1)]
  let h := hs ++ asNum u (a.lo.term i j)
  let h' := h ++ asNum (u+1) (a.hi.term i j)
  [row "fill" site "overflow" 1 vs hs (word 64 (a.lo.term i j)),
   row "fill" (site+1) "overflow" 1 v h (word 64 (a.hi.term i j)),
   row "fill" (site+2) "bounds" 1 w h' (.le (.iv u) (.iv (u+1))),
   row "fill" (site+2) "bounds" 2 w h' (.le (.iv (u+1)) (.len (.bv r)))]

def Call.rangeFacts (g : Call) (s : Cursor) (i j : Nat) :=
  g.a.facts i j (s.root g.a.root) (s.base+3) ++
  g.b.facts i j (s.root g.b.root) (s.base+7) ++
  g.c.facts i j (s.root g.c.root) (s.base+11)

def Call.rows (g : Call) (s : Cursor) (n i j : Nat) (vs : Vars) (hs : Facts) : List Row :=
  let a := s.root g.a.root
  let b := s.root g.b.root
  let c := s.root g.c.root
  let u := s.base
  let h := hs ++ s.grant n
  let h₁ := h ++ g.a.facts i j a (u+3)
  let h₂ := h₁ ++ g.b.facts i j b (u+7)
  let ready := h ++ g.rangeFacts s i j
  let vars := vs ++ s.names 12
  g.a.rows i j a (u+3) (s.temp+1) (s.site+2) (vs ++ s.names 0) h ++
  g.b.rows i j b (u+7) (s.temp+5) (s.site+5) (vs ++ s.names 4) h₁ ++
  g.c.rows i j c (u+11) (s.temp+9) (s.site+8) (vs ++ s.names 8) h₂ ++
  [row "fill" (s.site+11) "precondition" 1 vars ready (required a (u+5)),
   row "fill" (s.site+11) "precondition" 2 vars ready (required b (u+9)),
   row "fill" (s.site+11) "precondition" 3 vars ready (required c (u+13))]

-- Only the root numbers affect the returned variable names, version
-- counters and splice targets. The slice endpoints use the aliases above.
def Call.single (g : Call) (s : Cursor) (n i j : Nat) : Piece :=
  let r := g.atPoint 0 0
  let y := someTest (s.base+1) true
  let z := someTest (s.base+1) false
  let a := chooseRoot y z (s.root r.a.root) (r.left (s.base+17)) (r.left (s.base+19))
  let c := chooseRoot y z (s.root r.c.root) (r.right (s.base+17)) (r.right (s.base+19))
  let hs := s.alloc n ++ edges y z (Cross.unpack s.base ++ g.rangeFacts s i j ++ s.restore r) ++
    if r.a.root < r.c.root then a ++ c else c ++ a
  ⟨s.step r,(s.single n i r).vars,hs,g.rows s n i j⟩

end Makoto.S1.Grid
