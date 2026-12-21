import WeightedSyntax
import NestRunGuard

/-! Run each checked operation at its original Core site. A Boolean
join reserves the result immediately after the left subtree. The
right subtree runs only on the edge where its value is needed. -/
namespace Makoto.S1.Weighted
open Forest (Action)

def Cmp.binary : Cmp → Binary
  | .lt => .lt
  | .gt => .gt
  | .le => .le
  | .ge => .ge
  | .eq => .eq
  | .ne => .ne

def Guard.run : Guard → Nat → Nat → Nat → Frame → Option Frame
  | .cmp l r op,site,src,dst,s => do
    let t ← l.read site src dst s
    let u ← r.read (site+3) src (dst+3) t
    (execute ⟨6,site+6⟩ u (.bind (dst+6) (.binary op.binary
      (.copy (dst+2)) (.copy (dst+5))))).toOption
  | .neg p,site,src,dst,s => do
    let t ← p.run site src dst s
    (execute ⟨6,site+p.sites⟩ t (.bind (dst+p.slots) (.unary .not (.copy (dst+p.result))))).toOption
  | .join either p q,site,src,dst,s => do
    let t ← p.run site src dst s
    let branch := site+p.sites
    let out := dst+p.slots
    let flag ← (Dynamic.flagAt branch t (dst+p.result)).toOption
    if flag = either then
      let skip := if either then branch+1 else branch+q.sites+2
      (execute ⟨6,skip⟩ t (.bind out (.use (.const (.scalar (.flag either)))))).toOption
    else
      let rhs := if either then branch+2 else branch+1
      let u ← q.run rhs src (out+1) t
      (execute ⟨6,rhs+q.sites⟩ u (.bind out (.use (.copy (out+1+q.result))))).toOption

def Shape.test (q : Shape) (s : Frame) : Option (Bool × Frame) := do
  let d := q.layers.length
  let src := q.sizes.length+7*d-3
  let dst := q.sizes.length+7*d+4
  let site := 1+9*d
  let t ← q.guard.run site src dst s
  return (← (Dynamic.flagAt (site+q.guard.sites) t (dst+q.guard.result)).toOption,t)

def Shape.branch (q : Shape) (yes no : Action) : Action := fun s cursor => do
  let (take,t) ← q.test s
  if take then yes t cursor else no t cursor

def accumulate (l : Layer) (r d : Nat) (body : Action) : Action := fun s cursor => do
  let pos := r+7*d
  let t ← (execute ⟨6,6+9*d⟩ s (.bind (pos+7) (.use (.copy (pos+4))))).toOption
  let u ← (execute ⟨6,7+9*d⟩ t (.bind (pos+8)
    (.binary .mul (.copy (pos+7)) (.const (.num .usize l.weight))))).toOption
  let v ← (execute ⟨6,8+9*d⟩ u (.bind (pos+9)
    (.binary .add (.copy (pos+3)) (.const (.num .usize l.bias))))).toOption
  let w ← (execute ⟨6,9+9*d⟩ v (.bind (pos+10)
    (.binary .add (.copy (pos+9)) (.copy (pos+8))))).toOption
  body w cursor

def levels (r : Nat) (body : Action) (fuel : Nat) : List Layer → Nat → Action
  | [],_ => body
  | l::ls,d =>
    Grid.start (1+9*d) (if l.second then r+2 else r) (r+7*d+4)
      (accumulate l r d (levels r body fuel ls (d+1))) fuel

def Shape.nested (q : Shape) (yes no : Action) (fuel : Nat) : Action := fun s cursor => do
  let r := q.sizes.length
  let t ← (execute ⟨6,0⟩ s (.bind (r+3) (.use (.const (.num .usize 0))))).toOption
  levels r (q.branch yes no) fuel q.layers 0 t cursor

def ranges (g : Grid.Call) (site r d dst : Nat) (s : Frame) :=
  g.ranges site (r+7*d-3) dst s

def step (g : Grid.Call) (oracle : Heap.Oracle) (r d dst site : Nat) : Action := fun s cursor => do
  let ((grant,t),next) ← Chain.runBox (Forest.allocPlan r dst) dst s oracle cursor
  if grant then return (← Chain.invoke (g.plan dst) (← ranges g site r d dst t),next)
  return (t,next)

def Shape.run (q : Shape) (oracle : Heap.Oracle) (fuel : Nat) : Action :=
  let r := q.sizes.length
  let d := q.layers.length
  q.nested (step q.yes oracle r d (r+4+7*d+q.guard.slots) (2+9*d+q.guard.sites))
    (step q.no oracle r d (r+18+7*d+q.guard.slots) (14+9*d+q.guard.sites)) fuel

end Makoto.S1.Weighted
