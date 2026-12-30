import HostTypedForkWalk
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

/-- The caller supplies loop bounds only. Inspection determines
    the child, the match, the received argument list, the joined
    handle and the parent destination from decoded instructions. -/
def joinBody (p : Schema.Program) (b : Raw.Budget) (f : Func) (sizes : Sizes)
    (cfg : Raw.Config Raw.Window) (s : Calls.State) : Option JoinResults := do
  guard (cfg.ticks + 1 ≤ b.steps)
  let tr ← Spawn.atSite Raw.machine p cfg s
  let (mid,m) ← guarded Raw.machine p f b sizes.beforeArm
    (following Raw.machine p b (solo 0 cfg) cfg) tr.parent tr.dst
  let h ← Rejoin.select Raw.machine p mid m tr 2
  guard (mid.ticks + 1 ≤ b.steps)
  let (last,t) ← guarded Raw.machine p f b sizes.beforeJoin
    (enterArm Raw.machine p b mid) m h.slot
  let dst ← Rejoin.destination Raw.machine p last t tr h 2
  guard (last.ticks + 1 ≤ b.steps)
  close p b f sizes tr last t dst

theorem bodyChecked (ok : joinBody p b f sizes cfg s = some result) (seed : Seed) :
    ∃ tr mid last m t h dst, Caller Raw.machine p b (solo seed cfg) f tr cfg mid last
      s m t h sizes.beforeArm sizes.beforeJoin dst ∧
      Calls.enter p tr.fid tr.args (leftOver b last) sizes.workerFuel t.input =
        .success result.worker ∧
      Raw.Full.drive Raw.machine Calls.engine p f b sizes.afterFuel
        (awake p b last result.worker.state.ticks) (Rejoin.write t dst result.worker) =
          .success result.parent := by
  simp only [joinBody,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Prod.exists] at ok
  obtain ⟨_,time,tr,site,middle,st,pre,handle,arm,_,fits,stop,prior,post,dst,target,_,room,done⟩ := ok
  have ready : Ready (solo seed cfg) cfg b :=
    ⟨rfl,rfl,time,rfl,rfl,rfl,by simp [solo],by simp [solo]⟩
  exact ⟨tr,middle,stop,st,prior,handle,dst,
    ⟨ready,site,pre,arm,fits,post,target,room⟩,closed done⟩

#print axioms bodyChecked
end Makoto.S1.Cooperative.Network.Typed.Fork
