import DispatchSyntax
import GridRunCode

/-! A test evaluates the checked addition, bounds check, byte load,
comparison and flag in the live frame. Only the chosen arm advances
the allocation cursor. Its continuation uses the enclosing index. -/
namespace Makoto.S1.Dispatch
open Forest (Action)

def test (root offset threshold src dst site : Nat) (s : Frame) : Option (Bool × Frame) := do
  let t ← (execute ⟨6,site⟩ s (.bind dst (.binary .add (.copy src)
    (.const (.num .usize offset))))).toOption
  let u ← (execute ⟨6,site+1⟩ t (.bounds (dst+1) (.copy dst) ⟨root,[]⟩)).toOption
  let v ← (execute ⟨6,site+2⟩ u (.bind (dst+2) (.load ⟨root,[.index (dst+1)]⟩))).toOption
  let w ← (execute ⟨6,site+3⟩ v (.bind (dst+3) (.binary .lt (.copy (dst+2))
    (.const (.num .u8 threshold))))).toOption
  return (← (Dynamic.flagAt (site+4) w (dst+3)).toOption,w)

def branch (root offset threshold src dst site : Nat) (yes no more : Action) :
    Action := fun s cursor => do
  let (take,t) ← test root offset threshold src dst site s
  let (u,next) ← if take then yes t cursor else no t cursor
  more u next

def Code.run (oracle : Heap.Oracle) (n fuel : Nat) : Code → Nat → Nat → Nat → Action
  | .done,_,_,_,s,cursor => some (s,cursor)
  | .call g more,src,dst,site,s,cursor => do
    let (t,next) ← g.step oracle n src dst site s cursor
    more.run oracle n fuel src (dst+14) (site+12) t next
  | .loop b _ body more,src,dst,site,s,cursor => do
    let (t,next) ← Grid.start site (if b then n+2 else n) dst
      (body.run oracle n fuel dst (dst+3) (site+5)) fuel s cursor
    more.run oracle n fuel src (dst+3+body.slots) (site+5+body.sites) t next
  | .branch r o t y z more,src,dst,site,s,cursor =>
    Dispatch.branch r o t src dst site
      (y.run oracle n fuel src (dst+4) (site+5))
      (z.run oracle n fuel src (dst+4+y.slots) (site+5+y.sites))
      (more.run oracle n fuel src (dst+4+y.slots+z.slots) (site+5+y.sites+z.sites)) s cursor

def Shape.run (q : Shape) (oracle : Heap.Oracle) (fuel : Nat) : Action :=
  let n := q.sizes.length
  q.code.run oracle n fuel n (n+3) 0

end Makoto.S1.Dispatch
