import ForestRunStep

/-! Branches share the current oracle cursor. The arm executes before its
continuation, using its own static range of sites and local slots. A loop
reuses the scratch slots. A recursive call passes all roots by reference. -/
namespace Makoto.S1.Forest

abbrev Action := Frame → Nat → Option (Frame × Nat)

def branch (src dst site limit : Nat) (yes no more : Action) : Action := fun s cursor => do
  let t ← (execute ⟨6,site⟩ s (.bind dst (.binary .lt (.copy src)
    (.const (.num .usize limit))))).toOption
  let (u,next) ← if ← (Dynamic.flagAt (site+1) t dst).toOption then yes t cursor else no t cursor
  more u next

def Code.run (oracle : Heap.Oracle) (n src : Nat) : Code → Nat → Nat → Action
  | .done,_,_,s,cursor => some (s,cursor)
  | .call g more,dst,site,s,cursor => do
    let (t,next) ← g.step oracle n src dst site s cursor
    more.run oracle n src (dst+14) (site+12) t next
  | .branch limit y z more,dst,site,s,cursor =>
    Forest.branch src dst site limit
      (y.run oracle n src (dst+1) (site+2))
      (z.run oracle n src (dst+1+y.slots) (site+2+y.sites))
      (more.run oracle n src (dst+1+y.slots+z.slots) (site+2+y.sites+z.sites)) s cursor

def loopBody (body : Action) (n : Nat) : Nat → Action
  | 0,_,_ => none
  | fuel+1,s,cursor => do
    let t ← (execute ⟨6,2⟩ s (.bind (n+3) (.binary .gt (.copy (n+2))
      (.const (.num .usize 0))))).toOption
    if ← (Dynamic.flagAt 1 t (n+3)).toOption then
      let u ← (execute ⟨6,3⟩ t (.bind (n+4) (.binary .sub (.copy (n+2))
        (.const (.num .usize 1))))).toOption
      let v ← (execute ⟨6,4⟩ u (.assign ⟨n+2,[]⟩ (.copy (n+4)))).toOption
      let (w,next) ← body v cursor
      loopBody body n fuel w next
    else return (t,cursor)

def recurse (body : Action) (plan : Mixed.Plan) (n : Nat) : Nat → Action
  | 0,_,_ => none
  | fuel+1,s,cursor => do
    let t ← (execute ⟨6,0⟩ s (.bind (n+2) (.binary .gt (.copy n)
      (.const (.num .usize 0))))).toOption
    if ← (Dynamic.flagAt 1 t (n+2)).toOption then
      let u ← (execute ⟨6,2⟩ t (.bind (n+3) (.binary .sub (.copy n)
        (.const (.num .usize 1))))).toOption
      let (v,next) ← body u cursor
      let (saved,input) ← Mixed.prepare v plan
      let (out,last) ← recurse body plan n fuel input next
      return (← Mixed.finish plan saved out .unit,last)
    else return (t,cursor)

def Shape.run (q : Shape) (oracle : Heap.Oracle) (fuel : Nat) (s : Frame) (cursor : Nat) :
    Option (Frame × Nat) :=
  let n := q.sizes.length
  match q.form with
  | .straight _ => q.code.run oracle n n (n+2) 0 s cursor
  | .loop .. => do
    let t ← (execute ⟨6,0⟩ s (.bind (n+2) (.use (.copy n)))).toOption
    loopBody (q.code.run oracle n (n+2) (n+5) 5) n fuel t cursor
  | .recur _ => recurse (q.code.run oracle n (n+3) (n+4) 3) (recPlan n) n fuel s cursor

end Makoto.S1.Forest
