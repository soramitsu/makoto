import WindowsWorkerConcurrent

/-! Extract both typed continuations on the same decoded Core. One
    argument-free, result-free task yield separates the handle switch
    from its consuming join. Neither the handle nor the store changes
    at that instruction. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

def yieldSite (p : Schema.Program) (cfg : Raw.Config Raw.Window) : Bool :=
  match cfg.live.stack with
  | .block code :: _ =>
    match Raw.machine.fetch code with
    | some (⟨.Call none (.Fn i) [] [],_,_⟩,_) =>
      match p.fns[i]? with
      | some g =>
        match g.body,g.intrinsic,g.params,g.locals,g.ret with
        | none,some (.Sync .TaskYield),[],[],.Unit =>
          g.name.modName == "@builtin" && g.name.name == "task_yield" &&
          g.effects == [.Thread] && !g.mayDiverge && g.requires.isEmpty && g.ensures.isEmpty
        | _,_,_,_,_ => false
      | none => false
    | _ => false
  | _ => false

def yieldAt (p : Schema.Program) (fid : Nat) (b : Raw.Budget)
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
  let arm := enterArm Raw.machine p b mid
  guard (yieldSite p arm)
  let pause := Raw.step Raw.machine p b {moreTasks := true, switches := true} arm
  guard (pause.status = .switched ∧ pause.mark = .yield)
  let dst ← Rejoin.destination Raw.machine p pause.state tr.parent tr h 2
  guard (pause.state.ticks + 1 ≤ b.steps)
  let result ← close p b f sizes tr pause.state tr.parent dst
  guard (Rejoin.agrees p tr.parent tr result.worker)
  return (p,fid,f,result)

def executeYield (bs : List UInt8) (depth : Nat) (b : Raw.Budget)
    (args : List Raw.Full.Value) (input : Calls.Oracle) (sizes : Sizes) :
    Option (Schema.Program × Nat × Func × JoinResults) := do
  let p ← Raw.decodeAll bs
  let fid ← p.entry
  guard (Registry.checks p depth && Registry.defined p fid)
  yieldAt p fid b args input sizes

def verifyYield (bs : List UInt8) (depth : Nat) (b : Raw.Budget)
    (args : List Raw.Full.Value) (input : Calls.Oracle) (sizes : Sizes) :
    Option (Schema.Program × Nat × JoinResults) := do
  let (p,fid,f,result) ← executeYield bs depth b args input sizes
  guard (Post.clauses p f args result.parent.memory.live.store result.parent.value)
  return (p,fid,result)

variable {bs : List UInt8} {depth entry : Nat} {p : Schema.Program} {b : Raw.Budget}
    {args : List Raw.Full.Value} {input : Calls.Oracle} {sizes : Sizes} {result : JoinResults}

theorem yieldBody
    (ok : verifyYield bs depth b args input sizes = some (p,entry,result)) :
    ∃ (f : Func) (cfg : Raw.Config Raw.Window) (store : Store)
        (tr : Spawn.Transfer) (h : Rejoin.Handle) (dst : Nat),
      let s := Calls.boot f entry store b input
      let mid := following Raw.machine p b (solo 0 cfg) cfg
      let arm := enterArm Raw.machine p b mid
      let pause := Raw.step Raw.machine p b {moreTasks := true, switches := true} arm
      let joined := Rejoin.write tr.parent dst result.worker
      Calls.Begins p entry args b f cfg store ∧
      sizes.prefixSteps = 0 ∧ sizes.beforeArm = 0 ∧ sizes.beforeJoin = 0 ∧
      cfg.ticks + 1 ≤ b.steps ∧ Spawn.atSite Raw.machine p cfg s = some tr ∧
      Rejoin.select Raw.machine p mid tr.parent tr 2 = some h ∧ mid.ticks + 1 ≤ b.steps ∧
      yieldSite p arm = true ∧ pause.status = .switched ∧ pause.mark = .yield ∧
      Rejoin.destination Raw.machine p pause.state tr.parent tr h 2 = some dst ∧
      pause.state.ticks + 1 ≤ b.steps ∧
      Calls.enter p tr.fid tr.args (leftOver b pause.state) sizes.workerFuel tr.parent.input =
        .success result.worker ∧
      Rejoin.Installed p tr.parent tr dst result.worker joined ∧
      (Calls.engine.books joined).Perm (Calls.engine.books s) ∧
      Spawn.Accounted p s tr result.worker ∧
      Raw.Full.drive Raw.machine Calls.engine p f b sizes.afterFuel
        (awake p b pause.state result.worker.state.ticks) joined = .success result.parent := by
  simp only [verifyYield,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists,Prod.mk.injEq] at ok
  obtain ⟨p,entry,f,result,exec,_,post,rfl,rfl,rfl⟩ := ok
  simp only [executeYield,yieldAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at exec
  obtain ⟨p,_,entry,_,_,_,_,⟨deep,pre,early,late⟩,f,atFn,cfg,init,store,prep,
    _,room,tr,read,h,choice,_,fits,_,site,_,⟨status,mark⟩,dst,join,_,space,
    result,done,_,agree,rfl,rfl,rfl,rfl⟩ := exec
  have source : Raw.beginAt Raw.source p entry = some (Raw.erase Raw.machine cfg) := by
    rw [← Raw.initial Raw.machine,init]
    rfl
  have began : Calls.Begins p entry args b f cfg store := ⟨deep,atFn,init,source,prep⟩
  obtain ⟨worker,tail⟩ := closed done
  have installed := (Rejoin.located join).install (Rejoin.agreement.mp agree)
  have spawn := Spawn.checked read
  exact ⟨f,cfg,store,tr,h,dst,began,pre,early,late,room,read,choice,fits,site,status,mark,join,
    space,worker,installed,installed.books.trans spawn.parent.owners,Spawn.accounted spawn worker,tail⟩

#print axioms yieldBody
end Makoto.S1.Cooperative.Network.Typed.Fork
