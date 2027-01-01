import WindowsWorkerChecked
import HostTypedDeclinedCheck

/-! Prepare the entry and walk the ordinary prefix once. The same spawn
    must support both the successful join and the empty-handle arm.
    Each return is checked against the original caller clauses. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {input : Calls.Oracle}
variable {bs : List UInt8} {entry depth deniedFuel : Nat} {sizes : Sizes} {result : JoinResults}
    {args : List Raw.Full.Value} {refusal : Declined.Receipt Raw.Window}

def verifyOutcomes (bs : List UInt8) (depth : Nat) (b : Raw.Budget)
    (args : List Raw.Full.Value) (input : Calls.Oracle) (sizes : Sizes) (deniedFuel : Nat) :
    Option (Schema.Program × Nat × JoinResults × Declined.Receipt Raw.Window) := do
  let p ← Raw.decodeAll bs
  let fid ← p.entry
  guard (Registry.checks p depth && Registry.defined p fid)
  guard (0 < b.depth)
  let f ← p.fns[fid]?
  let q ← Raw.beginAt Raw.machine p fid
  let u ← Calls.prepare p f args
  let (cfg,s) ← walk p f b sizes.prefixSteps q (Calls.boot f fid u b input)
  guard (s.live.fid = fid)
  let pair ← joinBody p b f sizes cfg s
  guard (Post.clauses p f args pair.parent.memory.live.store pair.parent.value)
  let refusal ← Declined.check Raw.machine p b (solo 0 cfg) s false sizes.beforeArm deniedFuel
  guard (Post.clauses p f args refusal.out.memory.live.store refusal.out.value)
  return (p,fid,pair,refusal)

theorem branches
    (ok : verifyOutcomes bs depth b args input sizes deniedFuel = some (p,entry,result,refusal)) :
    verifyWindows bs depth b args input sizes = some (p,entry,result) ∧
    p.fns[entry]? = some refusal.caller ∧
    Post.clauses p refusal.caller args refusal.out.memory.live.store refusal.out.value ∧
    ∃ q u s, Calls.Begins p entry args b refusal.caller q u ∧
      Raw.Full.Live Raw.machine Calls.engine p refusal.caller b sizes.prefixSteps q
        (Calls.boot refusal.caller entry u b input) refusal.start s ∧
      joinBody p b refusal.caller sizes refusal.start s = some result ∧
      Declined.check Raw.machine p b (solo 0 refusal.start) s false sizes.beforeArm deniedFuel =
        some refusal ∧ Spawn.atSite Raw.machine p refusal.start s = some refusal.capture := by
  simp only [verifyOutcomes,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists,Prod.mk.injEq] at ok
  obtain ⟨p,dec,i,root,_,scan,_,pos,f,fn,q,init,u,prep,cfg,s,walkedTo,_,idAt,pair,join,_,yes,
    r,decline,_,no,rfl,rfl,rfl,rfl⟩ := ok
  obtain ⟨current,path,_⟩ := Declined.verified decline
  rw [idAt] at current
  cases Option.some.inj (fn.symm.trans current)
  have site : cfg = r.start := Option.some.inj path.atFork
  subst cfg
  have atSrc : Raw.beginAt Raw.source p i = some (Raw.erase Raw.machine q) := by
    rw [← Raw.initial Raw.machine,init]
    rfl
  refine ⟨?_,current,no,q,u,s,⟨pos,current,init,atSrc,prep⟩,walked walkedTo,join,decline,path.read⟩
  have loaded : verify bs b args input sizes = some (p,i,pair) := by
    simp only [verify,dec,Option.bind_eq_bind,Option.bind_some,root,pos,guard,ite_true,
      pure,fn,init,prep,walkedTo,join]
  simp only [verifyWindows,verifyPost,loaded,Option.bind_eq_bind,Option.bind_some,current,
    yes,scan,guard,ite_true,pure]

#print axioms branches
end Makoto.S1.Cooperative.Network.Typed.Fork
