import BlendSyntax
import DispatchRunCode

/-! Compute the signed index in source order before any guard or call.
Only the final checked conversion supplies an index to the body. Loop
continuations resume with the parent's slot and the updated arrays. -/
namespace Makoto.S1.Blend
open Forest (Action)

def prepare (n f src dst site : Nat) (s : Frame) : Except Fault Frame := do
  let t ← execute ⟨6,site+5⟩ s (.bind (dst+3) (.cast (.copy src) .i64 false))
  let u ← execute ⟨6,site+6⟩ t (.bind (dst+4) (.cast (.copy dst) .i64 false))
  let v ← execute ⟨6,site+7⟩ u (.bind (dst+5) (.binary .mul (.copy (dst+4)) (.copy (n+3+f))))
  let w ← execute ⟨6,site+8⟩ v (.bind (dst+6) (.binary .add (.copy (dst+3)) (.copy (dst+5))))
  execute ⟨6,site+9⟩ w (.bind (dst+7) (.cast (.copy (dst+6)) .usize false))

def scaled (n f src dst site : Nat) (body : Action) : Action := fun s cursor => do
  let t ← (prepare n f src dst site s).toOption
  body t cursor

def Code.run (oracle : Heap.Oracle) (n fuel : Nat) : Code → Nat → Nat → Nat → Action
  | .done,_,_,_,s,cursor => some (s,cursor)
  | .call g more,src,dst,site,s,cursor => do
    let (t,next) ← g.step oracle n src dst site s cursor
    more.run oracle n fuel src (dst+14) (site+12) t next
  | .loop b _ f body more,src,dst,site,s,cursor => do
    let (t,next) ← Grid.start site (if b then n+2 else n) dst
      (scaled n f src dst site (body.run oracle n fuel (dst+7) (dst+8) (site+10))) fuel s cursor
    more.run oracle n fuel src (dst+8+body.slots) (site+10+body.sites) t next
  | .branch r o t y z more,src,dst,site,s,cursor =>
    Dispatch.branch r o t src dst site
      (y.run oracle n fuel src (dst+4) (site+5))
      (z.run oracle n fuel src (dst+4+y.slots) (site+5+y.sites))
      (more.run oracle n fuel src (dst+4+y.slots+z.slots) (site+5+y.sites+z.sites)) s cursor

def Shape.run (q : Shape) (oracle : Heap.Oracle) (fuel : Nat) : Action :=
  let n := q.sizes.length
  q.code.run oracle n fuel n (n+3+q.factors.length) 0

end Makoto.S1.Blend
