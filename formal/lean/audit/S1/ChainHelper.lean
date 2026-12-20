import ChainAllocator

/-! Replay put's checked loads, stores, unbox and unit return from the
decoded statements. The allocator and helper are looked up separately.
The helper's loan paths provide the root and endpoint slots used at each
range check. Upper constants come from the enclosing decoded ranges. -/
namespace Makoto.S1.Chain

private def runBody (id : Nat) : List Schema.Stmt → Frame → Option Frame
  | [⟨.Return none,_,_⟩],s => some s
  | ⟨.BoundsCheck dst (.Const (.Int "0" .Usize)) root,site,_⟩ :: rest,s => do
    let t ← (execute ⟨id,site⟩ s (.bounds dst (.const (.num .usize 0))
      (Mixed.place root))).toOption
    runBody id rest t
  | ⟨.Let dst (.Load src),site,_⟩ :: rest,s => do
    let t ← (execute ⟨id,site⟩ s (.bind dst (.load (Mixed.place src)))).toOption
    runBody id rest t
  | ⟨.Let dst (.Unbox (.Move src)),site,_⟩ :: rest,s => do
    let t ← (execute ⟨id,site⟩ s (.bind dst (.unbox (.move src)))).toOption
    runBody id rest t
  | ⟨.Assign dst (.Copy src),site,_⟩ :: rest,s => do
    let t ← (execute ⟨id,site⟩ s (.assign (Mixed.place dst) (.copy src))).toOption
    runBody id rest t
  | _,_ => none

def runAt (p : Schema.Program) (id : Nat) (s : Frame) : Option Frame := do
  runBody id (← (p.fns[id]?).bind (·.body)) s

abbrev runPut (p : Schema.Program) := runAt p 5

theorem run_put {p : Schema.Program} {q : Shape} (h : interpret p = some q) (s : Frame) :
    runPut p s = put s := by
  obtain ⟨a,b,c,d,e,f,g,i,body⟩ := put_body h
  unfold runPut runAt
  rw [body]
  simp [runBody]
  rfl

def runSite (p : Schema.Program) (alloc helper : Schema.Stmt) (g : Call)
    (site src : Nat) (s : Frame) (grant : Bool) : Option Frame := do
  let (yes,t) ← runAllocator p alloc s grant
  if !yes then return t
  let plan ← Mixed.atCall p helper
  let [⟨_,⟨a,[.range i j]⟩,true,true⟩,⟨_,⟨b,[.range m n]⟩,false,true⟩,
       ⟨_,⟨c,[.range u v]⟩,true,true⟩] := plan.loans | none
  let f ← (execute ⟨6,site+2⟩ t (.range ⟨a,[]⟩ (.copy src) (.const (.num .usize g.hiA))
    i j)).toOption
  let r ← (execute ⟨6,site+3⟩ f (.range ⟨b,[]⟩ (.copy src) (.const (.num .usize g.hiB))
    m n)).toOption
  let w ← (execute ⟨6,site+4⟩ r (.range ⟨c,[]⟩ (.copy src) (.const (.num .usize g.hiC))
    u v)).toOption
  let (saved,input) ← Mixed.prepare w plan
  let out ← runAt p plan.id input
  Mixed.finish plan saved out .unit

theorem run_site_of {g : Call} {dst : Nat} {alloc helper : Schema.Stmt}
    {q : Shape} {p : Schema.Program} (h : interpret p = some q)
    (bindingAlloc : binding p alloc = some (allocPlan dst))
    (bindingHelper : binding p helper = some (g.plan dst))
    (site src : Nat) (s : Frame) (grant : Bool) :
    runSite p alloc helper g site src s grant = g.step site src dst s grant := by
  have plan := ordinary_binding bindingHelper (by change (5 : Nat) ≠ 8; decide)
  have same : runAt p 5 = put := funext (run_put h)
  simp [runSite,Call.step,run_allocator_of bindingAlloc,plan,Call.plan,same,Call.bounds,
    checkRange,invoke,Option.bind_assoc]
  apply congrArg (Option.bind (allocate dst s grant))
  funext pair
  rcases pair with ⟨yes,t⟩
  cases yes <;> rfl

end Makoto.S1.Chain
