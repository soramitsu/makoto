import WindowsPrefixFork

/-! Reconstruct both execution cursors from the actual spawn, option
    switch and task yield. Counting ignores no worker reads when the
    caller has its own input operations after the join. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def grantedCount (p : Schema.Program) (entry : Nat) (b : Raw.Budget)
    (args : List Raw.Full.Value) (input : Calls.Oracle) (r : JoinResults) : Option Nat := do
  let f ← p.fns[entry]?
  let cfg ← Raw.beginAt Raw.machine p entry
  let store ← Calls.prepare p f args
  let tr ← Spawn.atSite Raw.machine p cfg (Calls.boot f entry store b input)
  let mid := following Raw.machine p b (solo 0 cfg) cfg
  let arm := enterArm Raw.machine p b mid
  let pause := Raw.step Raw.machine p b {moreTasks := true, switches := true} arm
  return grantReads p b tr pause.state r

variable {p q : Schema.Program} {entry fid n : Nat} {f : Func} {b : Raw.Budget}
    {args : List Raw.Full.Value} {input : Calls.Oracle} {sizes : Sizes} {r : JoinResults}

theorem yieldAtInput
    (ok : yieldAt p entry b args input sizes = some (q,fid,f,r))
    (counted : grantedCount p entry b args input r = some n)
    {i : Calls.Oracle} (same : Agree n input i) :
    ∃ (a c : Calls.Oracle) (h j : List Calls.State),
      yieldAt p entry b args i sizes = some (q,fid,f,⟨replace r.worker a h,replace r.parent c j⟩) := by
  simp only [yieldAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,limits,g,atFn,cfg,init,store,prep,_,room,tr,read,h,choice,_,fits,
    _,site,_,pause,dst,join,_,space,result,done,_,agree,prog,idx,fn,rfl⟩ := ok
  have original : tr.parent.input = input := by
    rw [(Spawn.checked read).parent.update]
    rfl
  simp only [grantedCount,atFn,init,prep,read,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def,Option.some.injEq] at counted
  rw [← counted,← original] at same
  obtain ⟨a,c,hw,hp,closedAt⟩ := closeInput done same
  refine ⟨a,c,hw,hp,?_⟩
  simp only [yieldAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  exact ⟨⟨⟩,limits,g,atFn,cfg,init,store,prep,⟨⟩,room,Stdin.transferInput tr i,
    Stdin.siteInput read i,h,choice,⟨⟩,fits,⟨⟩,site,⟨⟩,pause,dst,join,⟨⟩,space,
    ⟨replace result.worker a hw,replace result.parent c hp⟩,closedAt,⟨⟩,agree,prog,idx,fn,rfl⟩

#print axioms yieldAtInput
end Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
