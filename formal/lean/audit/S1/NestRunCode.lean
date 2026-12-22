import NestDecodePlans
import GridRunCode

/-! Each new loop starts from the original i or j. Its body first
adds the decremented counter to the incoming sum. The inner guard
uses two freshly checked loads per reached comparison. -/
namespace Makoto.S1.Nest
open Forest (Action)

def ranges (g : Grid.Call) (site r d dst : Nat) (s : Frame) :=
  g.ranges site (r+4*d-3) dst s

def step (g : Grid.Call) (oracle : Heap.Oracle) (r d dst site : Nat) : Action := fun s cursor => do
  let ((grant,t),next) ← Chain.runBox (Forest.allocPlan r dst) dst s oracle cursor
  if grant then return (← Chain.invoke (g.plan dst) (← ranges g site r d dst t),next)
  return (t,next)

def Load.read (b : Load) (site src dst : Nat) (s : Frame) : Option Frame := do
  let t ← b.index.compute site src dst s
  let u ← (execute ⟨6,site+1⟩ t (.bounds (dst+1) (.copy dst) ⟨b.root,[]⟩)).toOption
  (execute ⟨6,site+2⟩ u (.bind (dst+2) (.load ⟨b.root,[.index (dst+1)]⟩))).toOption

def pairCode (left right : Load) (gt : Bool) (site src dst : Nat) (s : Frame) : Option Frame := do
  let t ← left.read site src dst s
  let u ← right.read (site+3) src (dst+3) t
  (execute ⟨6,site+6⟩ u (.bind (dst+6) (.binary (if gt then .gt else .lt)
    (.copy (dst+2)) (.copy (dst+5))))).toOption

def Extra.short (e : Extra) (site src dst : Nat) (take : Bool) (s : Frame) :
    Option (Bool × Frame) := do
  let u ← if take = e.either then
    let atSite := if e.either then site+8 else site+16
    (execute ⟨6,atSite⟩ s (.bind (dst+7) (.use (.const (.scalar (.flag e.either)))))).toOption
  else do
    let rhs := site + e.rhsOffset
    let t ← pairCode e.left e.right e.gt rhs src (dst+8) s
    (execute ⟨6,rhs+7⟩ t (.bind (dst+7) (.use (.copy (dst+14))))).toOption
  return (← (Dynamic.flagAt (site+17) u (dst+7)).toOption,u)

def Shape.test (q : Shape) (s : Frame) : Option (Bool × Frame) := do
  let d := q.layers.length
  let src := q.sizes.length+4*d-3
  let dst := q.sizes.length+4*d+4
  let site := 1+6*d
  let t ← pairCode q.left q.right q.gt site src dst s
  let take ← (Dynamic.flagAt (site+7) t (dst+6)).toOption
  match q.extra with
  | none => return (take,t)
  | some e => e.short site src dst take t

def Shape.branch (q : Shape) (yes no : Action) : Action := fun s cursor => do
  let (take,t) ← q.test s
  if take then yes t cursor else no t cursor

def accumulate (r d : Nat) (body : Action) : Action := fun s cursor => do
  let pos := r + 4*d
  let t ← (execute ⟨6,6+6*d⟩ s (.bind (pos+7)
    (.binary .add (.copy (pos+3)) (.copy (pos+4))))).toOption
  body t cursor

def levels (r : Nat) (body : Action) (fuel : Nat) : List Layer → Nat → Action
  | [],_ => body
  | l::ls,d =>
    Grid.start (1+6*d) (if l.second then r+2 else r) (r+4*d+4)
      (accumulate r d (levels r body fuel ls (d+1))) fuel

def Shape.nested (q : Shape) (yes no : Action) (fuel : Nat) : Action := fun s cursor => do
  let r := q.sizes.length
  let t ← (execute ⟨6,0⟩ s (.bind (r+3) (.use (.const (.num .usize 0))))).toOption
  levels r (q.branch yes no) fuel q.layers 0 t cursor

def Shape.run (q : Shape) (oracle : Heap.Oracle) (fuel : Nat) : Action :=
  let r := q.sizes.length
  let d := q.layers.length
  q.nested (step q.yes oracle r d (r+11+4*d+q.extraSlots) (9+6*d+q.extraSites))
    (step q.no oracle r d (r+25+4*d+q.extraSlots) (21+6*d+q.extraSites)) fuel

end Makoto.S1.Nest
