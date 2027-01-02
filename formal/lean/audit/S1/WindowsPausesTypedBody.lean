import WindowsPausesTypedScan

/-! Recover the worker and caller from the decoded entry. The
    handler accepts no other operations between the handle switch
    and the consuming join. The worker and resumed caller share a
    single step budget, including all of the caller's yields. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def atCount (k : Nat) (p : Schema.Program) (fid : Nat) (b : Raw.Budget)
    (args : List Raw.Full.Value) (input : Calls.Oracle) (sizes : Sizes) :
    Option (Schema.Program × Nat × Func × JoinResults) := do
  guard (0 < b.depth ∧ sizes.prefixSteps = 0 ∧ sizes.beforeArm = 0 ∧ sizes.beforeJoin = 0)
  let f ← p.fns[fid]?
  let cfg ← Raw.beginAt Raw.machine p fid
  let store ← Calls.prepare p f args
  let s := Calls.boot f fid store b input
  guard (cfg.ticks + 1 ≤ b.steps)
  let tr ← Spawn.atSite Raw.machine p cfg s
  let mid := following Raw.machine p b (solo 0 cfg) cfg
  let h ← Rejoin.select Raw.machine p mid tr.parent tr 2
  guard (mid.ticks + 1 ≤ b.steps)
  let last ← scan p b k (enterArm Raw.machine p b mid)
  let dst ← Rejoin.destination Raw.machine p last tr.parent tr h 2
  guard (last.ticks + 1 ≤ b.steps)
  let result ← close p b f sizes tr last tr.parent dst
  guard (Rejoin.agrees p tr.parent tr result.worker)
  return (p,fid,f,result)

def Granted (k : Nat) (q : Invocation.Request) (p : Schema.Program) (entry : Nat)
    (r : JoinResults) : Prop :=
  ∃ (f : Func) (cfg : Raw.Config Raw.Window) (store : Store) (tr : Spawn.Transfer)
      (h : Rejoin.Handle) (last : Raw.Config Raw.Window) (dst : Nat),
    let b := q.budget
    let s := Calls.boot f entry store b q.input
    let mid := following Raw.machine p b (solo 0 cfg) cfg
    let arm := enterArm Raw.machine p b mid
    let joined := Rejoin.write tr.parent dst r.worker
    Calls.Begins p entry q.args b f cfg store ∧
    q.sizes.prefixSteps = 0 ∧ q.sizes.beforeArm = 0 ∧ q.sizes.beforeJoin = 0 ∧
    cfg.ticks + 1 ≤ b.steps ∧ Spawn.atSite Raw.machine p cfg s = some tr ∧
    Rejoin.select Raw.machine p mid tr.parent tr 2 = some h ∧ mid.ticks + 1 ≤ b.steps ∧
    Yields p b k arm last ∧ last.ticks = arm.ticks + k ∧
    Rejoin.destination Raw.machine p last tr.parent tr h 2 = some dst ∧
    last.ticks + 1 ≤ b.steps ∧
    Calls.enter p tr.fid tr.args (leftOver b last) q.sizes.workerFuel tr.parent.input =
      .success r.worker ∧
    Rejoin.Installed p tr.parent tr dst r.worker joined ∧
    (Calls.engine.books joined).Perm (Calls.engine.books s) ∧
    Spawn.Accounted p s tr r.worker ∧
    Raw.Full.drive Raw.machine Calls.engine p f b q.sizes.afterFuel
      (awake p b last r.worker.state.ticks) joined = .success r.parent

variable {k fid entry : Nat} {q : Invocation.Request} {p u : Schema.Program}
    {f : Func} {r : JoinResults}

theorem body
    (ok : atCount k p entry q.budget q.args q.input q.sizes = some (u,fid,f,r)) :
    p = u ∧ entry = fid ∧ p.fns[entry]? = some f ∧ Granted k q p entry r := by
  simp only [atCount,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,⟨deep,pre,early,late⟩,g,atFn,cfg,init,store,prep,_,room,tr,read,h,choice,_,fits,
    last,steps,dst,join,_,space,result,done,_,agree,rfl,rfl,rfl,rfl⟩ := ok
  have source : Raw.beginAt Raw.source p entry = some (Raw.erase Raw.machine cfg) := by
    rw [← Raw.initial Raw.machine,init]
    rfl
  have began : Calls.Begins p entry q.args q.budget g cfg store := ⟨deep,atFn,init,source,prep⟩
  obtain ⟨worker,tail⟩ := closed done
  have installed := (Rejoin.located join).install (Rejoin.agreement.mp agree)
  have spawn := Spawn.checked read
  have path := scanned.mp steps
  exact ⟨rfl,rfl,atFn,g,cfg,store,tr,h,last,dst,began,pre,early,late,room,read,choice,fits,
    path,path.ticks,join,space,worker,installed,installed.books.trans spawn.parent.owners,
    Spawn.accounted spawn worker,tail⟩

#print axioms body
end Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
