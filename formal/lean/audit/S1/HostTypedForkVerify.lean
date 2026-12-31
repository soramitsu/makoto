import HostTypedForkBody
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

open Raw.Full
variable {C : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {cfg last : Raw.Config C} {x : System C Raw.Full.Value} {f : Func}
    {s t : Calls.State} {tr : Spawn.Transfer} {h : Rejoin.Handle} {id n : Nat}
    {codes : Codes Raw.Full.Value}

variable {mid : Raw.Config C} {m : Calls.State} {k dst : Nat}

variable {x : System Raw.Window Raw.Full.Value} {cfg mid last : Raw.Config Raw.Window}
    {out : Calls.Good} {fuel : Nat}

variable {start : Raw.Config Raw.Window} {parent : Calls.Good}
    {j i fid : Nat} {args : List Raw.Full.Value} {store : Store} {seed : Seed}
    {input : Calls.Oracle} {bs : List UInt8}

variable {sizes : Sizes} {result : JoinResults}

/-- The only hints are segment lengths and interpreter fuel. All data,
    oracles after entry, handles, control stacks and choices come from
    replay. This checks one successful launch and join, with an ordinary
    prefix, worker and continuation. -/
def verify (bs : List UInt8) (b : Raw.Budget) (args : List Raw.Full.Value)
    (input : Calls.Oracle) (sizes : Sizes) : Option (Schema.Program × Nat × JoinResults) := do
  let p ← Raw.decodeAll bs
  let fid ← p.entry
  guard (0 < b.depth)
  let f ← p.fns[fid]?
  let start ← Raw.beginAt Raw.machine p fid
  let store ← Calls.prepare p f args
  let (q,s) ← walk p f b sizes.prefixSteps start (Calls.boot f fid store b input)
  let result ← joinBody p b f sizes q s
  return (p,fid,result)

theorem verified (ok : verify bs b args input sizes = some (p,fid,result)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.entry = some fid ∧
    ∀ seed, Both p fid b seed result.parent result.worker ∧
      ∃ f q u c s t tr dst last mid m h,
        Calls.Begins p fid args b f q u ∧
        Raw.Full.Live Raw.machine Calls.engine p f b sizes.prefixSteps q
          (Calls.boot f fid u b input) c s ∧
        Caller Raw.machine p b (solo seed c) f tr c mid last s m t h
          sizes.beforeArm sizes.beforeJoin dst ∧
        Rejoin.Installed p t tr dst result.worker (Rejoin.write t dst result.worker) ∧
        (Calls.engine.books (Rejoin.write t dst result.worker)).Perm (Calls.engine.books s) ∧
        Spawn.Accounted p s tr result.worker ∧
        Calls.enter p tr.fid tr.args (leftOver b last)
          sizes.workerFuel t.input = .success result.worker ∧
        Raw.Full.drive Raw.machine Calls.engine p f b sizes.afterFuel
          (awake p b last result.worker.state.ticks) (Rejoin.write t dst result.worker) =
            .success result.parent := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨p,dec,fid,entry,_,depth,f,atFn,q,init,u,prep,c,s,front,_,join,rfl,rfl,rfl⟩ := ok
  refine ⟨Raw.uniqueAt dec,entry,?_⟩
  intro seed
  obtain ⟨tr,mid,last,m,t,h,dst,caller,worker,done⟩ := bodyChecked join seed
  have atSrc : Raw.beginAt Raw.source p fid = some (Raw.erase Raw.machine q) := by
    rw [← Raw.initial Raw.machine,init]
    rfl
  have began : Calls.Begins p fid args b f q u := ⟨depth,atFn,init,atSrc,prep⟩
  obtain ⟨installed,owners,replay⟩ := entered began (walked front) caller worker done
  exact ⟨replay,f,q,u,c,s,t,tr,dst,last,mid,m,h,began,walked front,caller,
    installed,owners,Spawn.accounted (Spawn.checked caller.read) worker,worker,done⟩

#print axioms verified
end Makoto.S1.Cooperative.Network.Typed.Fork
