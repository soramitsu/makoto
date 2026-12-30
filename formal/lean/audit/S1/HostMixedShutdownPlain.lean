import HostMixedShutdownRound

/-! The ordinary task model delegates PC 72 to the supplied
    base machine. A fault there rules out safety of the ordinary
    pool. The cooperative park transition has separate rules. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown
open Mutex.Accept
open Listener.Positive
open EchoReceive (putOther numberLive numberFree bitLive bitFree)
variable {p : Schema.Program} {f : Schema.Func} {body : Raw.Block} {fd x : Int}
    {cap total n i : Nat} {b : Raw.Budget} {s : Store} {v w a : Mutex.Start}

variable {z : Spans}

open Offset.Alone
open Listener.Configured (time)
variable {level minimum slice : Nat} {worker caller : Raw.Budget} {o : Heap.Oracle}
    {base : Mutex.Machine} {t : Mutex.Table}

open Listener.Configured (loopTop)

theorem Choice.fallback (h : Choice p f body z v fd cap total false)
    (src : Layout p f body z) (late : 38 ≤ v.ctrl.ticks) (level minimum slice : Nat)
    (worker : Raw.Budget) (base : Mutex.Machine) (caller : Raw.Budget) (o : Heap.Oracle) :
    (FirstPair.machineAt p level minimum slice worker base caller o).dispatch v =
      base.dispatch v := by
  have call : Constructor.current v =
      some ⟨37,72,48,.Const (.Int "18446744073709551615" .U64)⟩ := by
    rw [Constructor.current,h.ctrl]; rfl
  have skipMake : Constructor.make p caller v = none := by
    have active : v.data.host.calls.live.fid = 10 := h.base.caller.active
    have fn : p.fns[10]? = some f := h.base.caller.fn
    obtain ⟨loc,slot,ty⟩ := (Option.any_eq_true ..).mp src.result
    have ty' := of_decide_eq_true ty
    cases hit : Constructor.make p caller v with
    | none => rfl
    | some d =>
      obtain ⟨f',g,called,payload⟩ := (Constructor.prepared hit).source
      have same : f' = f := by
        have here := called.here
        rw [active,fn] at here
        exact (Option.some.inj here).symm
      subst f'
      obtain ⟨dest,atSlot,_,kind⟩ := payload.layout
      have dst : d.atSite.dst = 48 := by
        simp only [Constructor.make,call,Option.bind_eq_bind,Option.bind_eq_some_iff,
          Option.pure_def,Option.some.injEq,Prod.exists] at hit
        obtain ⟨_,rfl,_,_,_,_,_,_,_,_,_,_,rfl⟩ := hit
        rfl
      rw [dst,slot] at atSlot
      cases atSlot
      split at kind <;> simp [ty'] at kind
  have skipWrap : Constructor.wrapper p caller v = none := by
    simp only [Constructor.wrapper,call,Option.bind_eq_bind,Option.bind_some]
    cases Constructor.caller p caller v ⟨37,72,48,.Const (.Int "18446744073709551615" .U64)⟩
      <;> rfl
  have ordinary : sharedCopy v = false := by rw [sharedCopy,h.ctrl]; rfl
  have loop : loopTop v = false := by rw [loopTop,h.ctrl]; rfl
  have pc : Again.atPC v = 72 := by rw [Again.atPC,h.ctrl]; rfl
  have away : Raw.Full.place Raw.machine v.ctrl.live.stack ≠ 25 :=
    fun eq => (by decide : 72 ≠ 25) (pc.symm.trans eq)
  have skip : Response.attempt p level minimum slice v = none := by
    simp [Response.attempt,Listener.Configured.receive,Listener.Configured.eligible,
      loop,away,guard]
  have noSend : Listener.Configured.send p (time level minimum slice v) worker v = none := by
    cases hit : Listener.Configured.send p (time level minimum slice v) worker v with
    | none => rfl
    | some pair =>
      obtain ⟨v,c⟩ := pair
      have copy := (Listener.Configured.sent hit).copy
      rw [ordinary] at copy
      contradiction
  change (Response.control p level minimum slice worker caller o
    (OptionStep.returning p level minimum slice worker base)).dispatch v = _
  unfold Response.control Response.attempt at *
  simp only [Constructor.machine,Constructor.driver,Constructor.fallback,skipMake,skipWrap,
    Listener.Configured.ordinary (Response.away away),Listener.Configured.service,
    Nat.not_lt.mpr late,if_false,skip,noSend]
  unfold OptionStep.returning
  rw [Listener.Configured.required pc]
  exact OptionStep.nonzero (by rw [pc]; decide)

theorem Round.rejected {r : Mutex.Table} {e : Raw.Full.Fault}
    (h : Round p f body z v w fd cap total x
      (FirstPair.machineAt p level minimum slice worker base caller o) t r)
    (src : Layout p f body z) (late : 38 ≤ v.ctrl.ticks) (short : x < (total : Int)) (miss : base.dispatch w = .fault e) :
    ¬ Offset.Alone.Safe (FirstPair.machineAt p level minimum slice worker base caller o)
      (.running t) := by
  let m := FirstPair.machineAt p level minimum slice worker base caller o
  have choice := h.choice
  rw [decide_eq_false (show ¬ x ≥ (total : Int) by omega)] at choice
  have clock := h.elapsed
  have fallback := choice.fallback src (by omega) level minimum slice worker base caller o
  have bad : Tasks.Step m (.running r) (.fault e) :=
    .schedule h.active (by rw [show m.dispatch w = .fault e from fallback.trans miss]; exact .fault)
  obtain ⟨s,first,last⟩ := h.read
  exact fun safe => faultUnsafe (later (.step (.step (.step .refl first) last) bad) safe)

#print axioms Choice.fallback
#print axioms Round.rejected
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
