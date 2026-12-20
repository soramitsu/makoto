import GridDecodePlans
import ForestRunCode

/-! Each addition reads its own counter slot. Even a refused allocation
comes after the array load and comparison. The inner counter is freshly
initialized from j every time the outer loop takes its back edge. -/
namespace Makoto.S1.Grid
open Forest (Action allocPlan)

def Index.compute (e : Index) (site n dst : Nat) (s : Frame) : Option Frame :=
  (execute ⟨6,site⟩ s (.bind dst (.binary .add (.copy (e.source n))
    (.const (.num .usize e.offset))))).toOption

def Arg.check (b : Arg) (site n dst : Nat) (s : Frame) : Option Frame := do
  let t ← b.lo.compute site n dst s
  let u ← b.hi.compute (site+1) n (dst+1) t
  (execute ⟨6,site+2⟩ u (.range ⟨b.root,[]⟩ (.copy dst) (.copy (dst+1))
    (dst+2) (dst+3))).toOption

def Call.ranges (g : Call) (site n dst : Nat) (s : Frame) : Option Frame := do
  let t ← g.a.check (site+2) n (dst+2) s
  let u ← g.b.check (site+5) n (dst+6) t
  g.c.check (site+8) n (dst+10) u

-- The caller keeps x at n+1. Deeper nests shift the counter pair independently.
def Call.step (g : Call) (oracle : Heap.Oracle) (n dst site : Nat)
    (s : Frame) (cursor : Nat) (src : Nat := n) : Option (Frame × Nat) := do
  let ((grant,t),next) ← Chain.runBox (allocPlan n dst) dst s oracle cursor
  if grant then return (← Chain.invoke (g.plan dst) (← g.ranges site src dst t),next)
  return (t,next)

def Shape.test (q : Shape) (s : Frame) : Option (Bool × Frame) := do
  let n := q.sizes.length
  let t ← q.index.compute 10 n (n+9) s
  let u ← (execute ⟨6,11⟩ t (.bounds (n+10) (.copy (n+9)) ⟨q.root,[]⟩)).toOption
  let v ← (execute ⟨6,12⟩ u (.bind (n+11) (.load ⟨q.root,[.index (n+10)]⟩))).toOption
  let w ← (execute ⟨6,13⟩ v (.bind (n+12) (.binary .lt (.copy (n+11))
    (.const (.num .u8 q.threshold))))).toOption
  return (← (Dynamic.flagAt 14 w (n+12)).toOption,w)

def Shape.branch (q : Shape) (yes no : Action) : Action := fun s cursor => do
  let (take,t) ← q.test s
  if take then yes t cursor else no t cursor

def countdown (site dst : Nat) (body : Action) : Nat → Action
  | 0,_,_ => none
  | fuel+1,s,cursor => do
    let t ← (execute ⟨6,site+2⟩ s (.bind (dst+1) (.binary .gt (.copy dst)
      (.const (.num .usize 0))))).toOption
    if ← (Dynamic.flagAt (site+1) t (dst+1)).toOption then
      let u ← (execute ⟨6,site+3⟩ t (.bind (dst+2) (.binary .sub (.copy dst)
        (.const (.num .usize 1))))).toOption
      let v ← (execute ⟨6,site+4⟩ u (.assign ⟨dst,[]⟩ (.copy (dst+2)))).toOption
      let (w,next) ← body v cursor
      countdown site dst body fuel w next
    else return (t,cursor)

def start (site src dst : Nat) (body : Action) (fuel : Nat) : Action := fun s cursor => do
  let t ← (execute ⟨6,site⟩ s (.bind dst (.use (.copy src)))).toOption
  countdown site dst body fuel t cursor

def Shape.nested (q : Shape) (yes no : Action) (fuel : Nat) : Action :=
  let n := q.sizes.length
  start 0 n (n+3) (start 5 (n+2) (n+6) (q.branch yes no) fuel) fuel

def Shape.run (q : Shape) (oracle : Heap.Oracle) (fuel : Nat) : Action :=
  let n := q.sizes.length
  q.nested (q.yes.step oracle n (n+13) 15) (q.no.step oracle n (n+27) 27) fuel

end Makoto.S1.Grid
