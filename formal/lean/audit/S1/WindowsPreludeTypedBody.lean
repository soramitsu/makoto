import WindowsPreludeTypedWalk

/-! Execute the prefix once. The two arms use exactly the same caller
    control, data, and transfer, including any reads before the spawn.
    Only consecutive yields may intervene between switch and join. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prelude
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def atEntry (k : Nat) (p : Schema.Program) (entry : Nat) (q : Invocation.Request) :
    Option (Tape × JoinResults × Invocation.Denial) := do
  let b := q.budget
  guard (0 < b.depth ∧ q.sizes.beforeArm = 0 ∧ q.sizes.beforeJoin = 0)
  let f ← p.fns[entry]?
  let start ← Raw.beginAt Raw.machine p entry
  let store ← Calls.prepare p f q.args
  let (early,cfg,s) ← walk p f b q.sizes.prefixSteps start (Calls.boot f entry store b q.input)
  guard (cfg.live.fid = entry ∧ s.live.fid = entry)
  guard (cfg.ticks + 1 ≤ b.steps)
  let tr ← Spawn.atSite Raw.machine p cfg s
  let mid := following Raw.machine p b (solo 0 cfg) cfg
  let h ← Rejoin.select Raw.machine p mid tr.parent tr 2
  guard (mid.ticks + 1 ≤ b.steps)
  let last ← Pauses.scan p b k (enterArm Raw.machine p b mid)
  let dst ← Rejoin.destination Raw.machine p last tr.parent tr h 2
  guard (last.ticks + 1 ≤ b.steps)
  let result ← close p b f q.sizes tr last tr.parent dst
  guard (Rejoin.agrees p tr.parent tr result.worker)
  let no ← Declined.check Raw.machine p b (solo 0 cfg) s false 0 q.deniedFuel
  return (early,result,no)

def GrantedAt (k : Nat) (q : Invocation.Request) (p : Schema.Program) (entry : Nat)
    (early : Tape) (r : JoinResults) (f : Func) (cfg : Raw.Config Raw.Window)
    (s : Calls.State) (tr : Spawn.Transfer) : Prop :=
  ∃ (start : Raw.Config Raw.Window) (store : Store) (h : Rejoin.Handle)
      (last : Raw.Config Raw.Window) (dst : Nat),
    let b := q.budget
    let boot := Calls.boot f entry store b q.input
    let mid := following Raw.machine p b (solo 0 cfg) cfg
    let arm := enterArm Raw.machine p b mid
    let joined := Rejoin.write tr.parent dst r.worker
    Calls.Begins p entry q.args b f start store ∧
    walk p f b q.sizes.prefixSteps start boot = some (early,cfg,s) ∧
    early.length = q.sizes.prefixSteps ∧
    Raw.Full.Live Raw.machine Calls.engine p f b q.sizes.prefixSteps start boot cfg s ∧
    (∀ seed code, run Raw.machine p b code (initial Raw.machine p entry seed) early =
      solo seed cfg) ∧
    cfg.live.fid = entry ∧ s.live.fid = entry ∧
    q.sizes.beforeArm = 0 ∧ q.sizes.beforeJoin = 0 ∧
    cfg.ticks + 1 ≤ b.steps ∧ Spawn.atSite Raw.machine p cfg s = some tr ∧
    Rejoin.select Raw.machine p mid tr.parent tr 2 = some h ∧ mid.ticks + 1 ≤ b.steps ∧
    Pauses.Yields p b k arm last ∧ last.ticks = arm.ticks + k ∧
    Rejoin.destination Raw.machine p last tr.parent tr h 2 = some dst ∧
    last.ticks + 1 ≤ b.steps ∧
    Calls.enter p tr.fid tr.args (leftOver b last) q.sizes.workerFuel tr.parent.input =
      .success r.worker ∧
    Rejoin.Installed p tr.parent tr dst r.worker joined ∧
    (Calls.engine.books joined).Perm (Calls.engine.books s) ∧
    Spawn.Accounted p s tr r.worker ∧
    Raw.Full.drive Raw.machine Calls.engine p f b q.sizes.afterFuel
      (awake p b last r.worker.state.ticks) joined = .success r.parent

def Granted (k : Nat) (q : Invocation.Request) (p : Schema.Program) (entry : Nat)
    (early : Tape) (r : JoinResults) : Prop :=
  ∃ f cfg s tr, GrantedAt k q p entry early r f cfg s tr

variable {k entry : Nat} {q : Invocation.Request} {p : Schema.Program}
    {early : Tape} {r : JoinResults} {no : Invocation.Denial}

theorem body (ok : atEntry k p entry q = some (early,r,no)) :
    p.fns[entry]? = some no.caller ∧
    (∃ s, GrantedAt k q p entry early r no.caller no.start s no.capture ∧
      Declined.check Raw.machine p q.budget (solo 0 no.start) s false 0 q.deniedFuel = some no) ∧
    ∀ seed code, Recovery p entry q.budget seed code early 0 no := by
  simp only [atEntry,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists,Prod.mk.injEq] at ok
  obtain ⟨_,⟨deep,arm,late⟩,f,atFn,start,init,store,prep,xs,cfg,s,first,_,⟨cur,active⟩,
    _,room,tr,read,h,choice,_,fits,last,steps,dst,join,_,space,result,done,_,agree,
    refusal,bad,rfl,rfl,rfl⟩ := ok
  obtain ⟨caller,path,_⟩ := Declined.verified bad
  rw [active] at caller
  have site : cfg = refusal.start := Option.some.inj path.atFork
  subst cfg
  have capture := Option.some.inj (read.symm.trans path.read)
  subst tr
  have fn := Option.some.inj (atFn.symm.trans caller)
  subst f
  have source : Raw.beginAt Raw.source p entry = some (Raw.erase Raw.machine start) := by
    rw [← Raw.initial Raw.machine,init]
    rfl
  have began : Calls.Begins p entry q.args q.budget refusal.caller start store :=
    ⟨deep,caller,init,source,prep⟩
  obtain ⟨len,live,played⟩ := walked first
  have arrived : ∀ seed code, run Raw.machine p q.budget code
      (initial Raw.machine p entry seed) xs = solo seed refusal.start := by
    intro seed code
    rw [Typed.start seed init]
    exact played seed code
  obtain ⟨worker,tail⟩ := closed done
  have installed := (Rejoin.located join).install (Rejoin.agreement.mp agree)
  have spawn := Spawn.checked read
  have pauses := Pauses.scanned.mp steps
  refine ⟨caller,⟨s,?_,bad⟩,fun seed code => recovery (arrived seed code) bad⟩
  exact ⟨start,store,h,last,dst,began,first,len,live,arrived,cur,active,arm,late,room,read,
    choice,fits,pauses,pauses.ticks,join,space,worker,installed,
    installed.books.trans spawn.parent.owners,Spawn.accounted spawn worker,tail⟩

#print axioms body
end Makoto.S1.Cooperative.Network.Typed.Fork.Prelude
