import HostCellRelayExit

/-! A successful continuous return gives an exact threshold for all
    step allowances at the same depth. One tick below it both releases
    have happened inside the checked turn, but the caller still needs
    to return. A refused turn publishes no task update. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Budget
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b d : Raw.Budget}
    {y z : Config} {u : Mem} {w : Start} {a : Table}

structure Tail (p : Schema.Program) (f : Func) (b : Raw.Budget) (w : Start)
    (y : Config) (u : Mem) : Prop where
  lookup : p.fns[7]? = some f
  close : EchoClose.accepts p = true
  worker : w.ctrl.live.fid = 7
  site : Raw.Full.place Raw.machine w.ctrl.live.stack = 53
  zero : (store w).locals[3]? = some (number 0 .U64)
  steps : ∃ c m slots v, Continuous.run p f b 4 w.ctrl w.data.host = some (c,m) ∧
    WorkerTurn.release f w.aux = some slots ∧ Continuous.drops p b c = some v ∧
    Continuous.run p f b 1 v m = some (y,u)

theorem tail (ok : Continuous.endAt p d w = some z) :
    ∃ f y u, Tail p f d w y u ∧ Continuous.exit p f d y u = some z ∧
      z.ticks = w.ctrl.ticks+7 := by
  simp only [Continuous.endAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Prod.exists,
    Bool.and_eq_true,beq_iff_eq,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨f,slot,_,⟨⟨⟨close,fid⟩,site⟩,zero⟩,c,m,start,slots,cleared,v,drop,y,u,back,_,last,
    _,⟨time,_⟩,rfl⟩ := ok
  exact ⟨f,y,u,⟨slot,close,fid,site,zero,c,m,slots,v,start,cleared,drop,back⟩,last,time⟩

theorem Tail.transfer (h : Tail p f d w y u) (depth : b.depth = d.depth) (paid : y.ticks ≤ b.steps) :
    Tail p f b w y u := by
  obtain ⟨c,m,slots,v,start,cleared,drop,back⟩ := h.steps
  have resume := Nat.le_trans (Continuous.Rounds.elapsed (Continuous.traced back).live) paid
  have released := drops drop
  have enough := Nat.le_trans released.1 resume
  exact ⟨h.lookup,h.close,h.worker,h.site,h.zero,c,m,slots,v,continuous depth enough start,
    cleared,released.2 b depth resume,continuous depth paid back⟩

theorem Tail.finish (h : Tail p f b w y u) (last : Continuous.exit p f b y u = some z)
    (time : z.ticks = w.ctrl.ticks+7) (paid : z.ticks ≤ b.steps) :
    Continuous.endAt p b w = some z := by
  obtain ⟨c,m,slots,v,start,cleared,drop,back⟩ := h.steps
  simp [Continuous.endAt,h.lookup,h.close,h.worker,h.site,h.zero,start,cleared,drop,back,last,
    guard,time,show w.ctrl.ticks+7 ≤ b.steps by omega]

theorem threshold (ok : Continuous.endAt p d w = some z) (depth : b.depth = d.depth) :
    Continuous.endAt p b w = if w.ctrl.ticks+7 ≤ b.steps then some z else none := by
  obtain ⟨g,c,m,steps,last,time⟩ := tail ok
  obtain ⟨_,_,cost,run,_⟩ := exit last
  split
  · exact (steps.transfer depth (by omega)).finish (run b depth (by omega)) time (by omega)
  cases tried : Continuous.endAt p b w with
  | none => rfl
  | some t =>
    obtain ⟨_,_,charged,limit,_⟩ := Continuous.returned tried
    omega

theorem oneShort (ok : Continuous.endAt p d w = some z) (depth : b.depth = d.depth)
    (short : b.steps = w.ctrl.ticks+6) :
    Continuous.endAt p b w = none ∧
    ∃ g c m, Tail p g b w c m ∧ c.live.fid = 14 ∧ c.saved = [] ∧ c.ticks = b.steps ∧
      TimedOut p g b c m (Raw.Full.place Raw.machine c.live.stack) := by
  obtain ⟨g,c,m,steps,last,time⟩ := tail ok
  obtain ⟨fid,caller,cost,_,fails⟩ := exit last
  rw [threshold ok depth,if_neg (by omega)]
  exact ⟨rfl,g,c,m,steps.transfer depth (by omega),fid,caller,by omega,fails b (by omega)⟩

theorem nextAt (ok : Continuous.endAt p d w = some z) (depth : b.depth = d.depth)
    (live : a.tasks.read 2 = some (.live 14 w)) :
    Continuous.Rounds.next p b a =
      if w.ctrl.ticks+7 ≤ b.steps then
        some {a with tasks := a.tasks.put 2 (some (.done 14 Raw.Full.unit))}
      else none := by
  obtain ⟨g,c,m,steps,_⟩ := tail ok
  have outcome := threshold ok depth
  split
  · rename_i enough
    have room : spent Raw.machine b w.ctrl = false := by
      unfold spent
      split <;> simp [show ¬ b.steps ≤ w.ctrl.ticks by omega]
    rw [if_pos enough] at outcome
    simp [Continuous.Rounds.next,live,Continuous.locate,steps.lookup,Continuous.find,room,
        steps.worker,steps.site,guard,outcome]
  · rename_i insufficient
    rw [if_neg insufficient] at outcome
    cases room : spent Raw.machine b w.ctrl <;>
      simp [Continuous.Rounds.next,live,Continuous.locate,steps.lookup,Continuous.find,room,
        steps.worker,steps.site,guard,outcome]
    intro candidate impossible
    contradiction

#print axioms tail
#print axioms Tail.transfer
#print axioms Tail.finish
#print axioms threshold
#print axioms oneShort
#print axioms nextAt
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Budget
