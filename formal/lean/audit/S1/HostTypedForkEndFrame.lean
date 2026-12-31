import HostTypedForkVerify
import HostTypedDeclinedLedger

/-! An intervening spawn, option match, and join preserve the original
    caller's frame, including the values seen through borrowed parameters.
    The worker has a separate stack and cannot consume parent stack room. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {f : Func}
    {cfg mid last start : Raw.Config Raw.Window} {s t m : Calls.State}
    {tr : Spawn.Transfer} {h : Rejoin.Handle} {i n k j fid dst : Nat}
    {store : Store} {args : List Raw.Full.Value} {seed : Seed}
    {input : Calls.Oracle} {out worker : Calls.Good}


def Frame (s t : Calls.State) := t.bottom = s.bottom ∧ t.depth = s.depth

theorem Frame.trans (one : Frame s m) (two : Frame m t) : Frame s t :=
  ⟨two.1.trans one.1,two.2.trans one.2⟩

theorem Frame.live (path : Live Raw.machine Calls.engine p f b n cfg s last t) :
    Frame s t := by
  induction path with
  | here => exact ⟨rfl,rfl⟩
  | @more _ q _ _ _ _ go _ rest =>
    exact Frame.trans (Calls.effectKeeps (c := q) go.1) rest

theorem Caller.frame (caller : Caller Raw.machine p b (solo seed cfg)
    f tr cfg mid last s m t h n k dst)
    (install : Rejoin.Installed p t tr dst worker (Rejoin.write t dst worker)) :
    Frame s (Rejoin.write t dst worker) := by
  have cap := (Spawn.checked caller.read).parent
  have launch : Frame s tr.parent := by
    refine ⟨by rw [Calls.State.bottom,cap.tags]; rfl,?_⟩
    rw [cap.update]
    rfl
  have resume : Frame t (Rejoin.write t dst worker) :=
    ⟨by rw [Calls.State.bottom,install.tags]; rfl,rfl⟩
  exact launch.trans ((Frame.live caller.early.live).trans
    ((Frame.live caller.late.live).trans resume))

theorem Caller.synced (caller : Caller Raw.machine p b (solo seed cfg)
    f tr cfg mid last s m t h n k dst) (began : Calls.Synced b cfg s) (worker : Calls.Good) :
    Calls.Synced b (awake p b last worker.state.ticks) (Rejoin.write t dst worker) := by
  have launch : Calls.Synced b (following Raw.machine p b (solo seed cfg) cfg) tr.parent := by
    have site := Spawn.checked caller.read
    obtain ⟨_,_,_,_,_,stack,hit⟩ := site.fetch
    have time : cfg.ticks + 1 ≤ b.steps := caller.ready.room
    rw [site.parent.update]
    simp only [following,event,solo,Raw.step,Raw.dispatch,stack,Raw.fetch,hit,
      Raw.locking,advise,site.command,switches,request,encode,Raw.plan,
      Bool.false_and,Bool.false_eq_true,↓reduceIte,gt_iff_lt,Nat.not_lt.mpr time,Raw.act]
    exact began
  have first := Calls.reachesSynced launch caller.early.live
  have choice : Calls.Synced b (enterArm Raw.machine p b mid) m := by
    obtain ⟨_,_,_,_,_,_,_,stack,hit⟩ := (Rejoin.selected caller.choice).fetch
    simp [enterArm,Raw.step,Raw.dispatch,stack,Raw.fetch,hit,Raw.locking,Raw.plan,Raw.act,
      Raw.moving,Raw.Config.set,Nat.not_lt.mpr caller.fits]
    exact first
  have second := Calls.reachesSynced choice caller.late.live
  obtain ⟨_,_,_,_,_,_,_,stack,hit,index,decl⟩ := (Rejoin.located caller.join).fetch
  simp [awake,Raw.step,Raw.dispatch,stack,Raw.fetch,hit,Raw.locking,Raw.plan,Raw.invoke,
    index,decl.body,Raw.act,Nat.not_lt.mpr caller.room]
  exact second

#print axioms Frame.trans
#print axioms Frame.live
#print axioms Caller.frame
#print axioms Caller.synced
end Makoto.S1.Cooperative.Network.Typed.Fork
