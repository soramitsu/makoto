import ValidatorBridgeJoinHandles

/-! Relate the closure's handle observations to the existing runtime
    handoff. The spawn and detach checks use the actual operand move
    rules on the parent state. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Interprocedural.Service
open Schema Raw Raw.Full HostLive Static
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {r : Report} {n : Nat}
    {m a : SharedCells.Handle} {flag : Bool} {s : St} {t : Out}

theorem handoff (ok : Checked p n r) (mutex : m.kind = .mutex) (counter : a.kind = .atomic)
    (socket port : Int) :
    ∃ child worker args x y, p.fns[14]? = some child ∧ p.fns[7]? = some worker ∧
      child.body = some (EchoClosure.callBody args x y) ∧
      FixedSlots.Supports (FixedSlots.roots worker) (EchoClosure.handles m a) ∧
      Closure.relay (EchoShared.child m a socket port) args =
        some (EchoShared.child m a socket port,EchoClosure.residue socket port) ∧
      r.child.mapM (observed [1,2]) = some
        [some (FixedSlots.roots worker),
         some ([1,2].filter (fun i => (EchoClosure.residue socket port i).isSome)),none] := by
  obtain ⟨c,w,args,x,y,ci,wi,contract,body,_,ready,relay,_⟩ :=
    EchoClosure.forward ok.handoff mutex counter socket port
  have roots : FixedSlots.roots w = [1,2] := of_decide_eq_true (Bool.and_eq_true_iff.mp contract).2
  refine ⟨c,w,args,x,y,ci,wi,body,ready,relay,?_⟩
  rw [roots]
  exact ok.child.1

theorem spawn (ok : externals p f flag (.Spawn 35 14 [.Copy 27,.Move 32,.Move 34,.Copy 21]) s = some t) :
    ∃ ts u v, Static.operands p f s [.Copy 27,.Move 32,.Move 34,.Copy 21] = some (ts,u) ∧
      Static.bind p f u 35 (.Option (.Task .Unit)) = some v ∧ t = ⟨some v,[]⟩ := by
  simp only [externals,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨ts,u,run,v,bound,rfl⟩ := ok
  exact ⟨ts,u,v,run,bound,rfl⟩

theorem detach (ok : externals p f flag (.Call none (.Fn 36) [.Value (.Move 39)] []) s = some t) :
    s.ready ⟨39,[]⟩ = true ∧ ∃ u, s.set 39 false false = some u ∧ t = ⟨some u,[]⟩ := by
  simp only [externals,Static.operand,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq,guarded,Bool.and_eq_true,Prod.mk.injEq] at ok
  obtain ⟨_,_,⟨_,_,_,⟨ready,_⟩,u,clear,_,rfl⟩,rfl⟩ := ok
  exact ⟨ready,u,clear,rfl⟩

#print axioms handoff
#print axioms spawn
#print axioms detach
end Makoto.S1.ValidatorBridge.Flow.Joins.Interprocedural.Service
