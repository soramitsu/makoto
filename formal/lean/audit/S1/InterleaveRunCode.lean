import InterleaveSyntax
import GridRunCode

/-! The continuation resumes at the parent index and the next allocation
cursor. Every iteration evaluates the product before entering the body. -/
namespace Makoto.S1.Interleave
open Forest (Action)

def scaleIndex (n dst site : Nat) (body : Action) : Action := fun s cursor => do
  let t ← (execute ⟨6,site+5⟩ s (.bind (dst+3)
    (.binary .mul (.copy dst) (.copy (n+3))))).toOption
  body t cursor

def addIndex (acc : Bool) (src dst site : Nat) (body : Action) : Action := fun s cursor => do
  if acc then
    let t ← (execute ⟨6,site+6⟩ s (.bind (dst+4)
      (.binary .add (.copy src) (.copy (dst+3))))).toOption
    body t cursor
  else body s cursor

def Code.run (oracle : Heap.Oracle) (n fuel : Nat) : Code → Nat → Nat → Nat → Action
  | .done,_,_,_,s,cursor => some (s,cursor)
  | .call g more,src,dst,site,s,cursor => do
    let (t,next) ← g.step oracle n src dst site s cursor
    more.run oracle n fuel src (dst+14) (site+12) t next
  | .loop b _ acc body more,src,dst,site,s,cursor => do
    let (t,next) ← Grid.start site (if b then n+2 else n) dst
      (scaleIndex n dst site (addIndex acc src dst site
        (body.run oracle n fuel (dst+3+acc.toNat) (dst+4+acc.toNat) (site+6+acc.toNat)))) fuel s cursor
    more.run oracle n fuel src (dst+4+acc.toNat+body.slots) (site+6+acc.toNat+body.sites) t next

def Shape.run (q : Shape) (oracle : Heap.Oracle) (fuel : Nat) : Action :=
  let n := q.sizes.length
  q.code.run oracle n fuel n (n+4) 0

end Makoto.S1.Interleave
