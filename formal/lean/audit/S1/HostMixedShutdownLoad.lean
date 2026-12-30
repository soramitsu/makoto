import HostMixedShutdownSource

/-! The atomic request and the cursor resumed by its actual word. -/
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

theorem Live.moved (h : Live p f v fd cap total)
    (data : Count p f s fd cap total) (c : Ctrl) :
    Live p f (Mutex.movedTo v c s) fd cap total :=
  ⟨⟨⟨h.base.caller.fn,h.base.caller.active,h.base.caller.views⟩,
    h.base.saved,h.base.back,rfl⟩,data,h.held,h.bounds⟩

private theorem guarded {α : Type} {c : Bool} {k : Unit → Option α} {x : α}
    (h : (guard c >>= k) = some x) : c = true := by
  cases c <;> first | rfl | contradiction

private theorem bareAt {sites : EchoCounter.Site → Stmt} (lookup : EchoCounter.locations p = some sites) :
    ∃ g, p.fns[22]? = some g ∧ g.body = none := by
  have check := guarded (c := (p.fns[21]?).any (EchoCounter.decl true) &&
    (p.fns[22]?).any (EchoCounter.decl false)) (k := _) lookup
  obtain ⟨g,idx,h⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp check).2
  unfold EchoCounter.decl at h
  have h1 := (Bool.and_eq_true_iff.mp h).1
  have h2 := (Bool.and_eq_true_iff.mp h1).1
  have h3 := (Bool.and_eq_true_iff.mp h2).1
  exact ⟨g,idx,Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp h3).2⟩

theorem bare (ok : EchoCounter.accepts p = true) :
    ∃ g, p.fns[22]? = some g ∧ g.body = none := by
  simp only [EchoCounter.accepts,Option.any_eq_true,Bool.and_eq_true] at ok
  exact bareAt ok.2.choose_spec.1

theorem requestStep (ok : EchoCounter.accepts p = true) (body : Raw.Block) (z : Spans)
    (paid : n < b.steps) :
    let c := atPC body z 0 n
    let e := Raw.step Raw.machine p b {} c
    spent Raw.machine b c = false ∧ e.status = .running ∧ e.state = atPC body z 1 (n+1) := by
  obtain ⟨_,fn,bodyless⟩ := bare ok
  have fetch : Raw.machine.fetch ⟨code z,0⟩ = some
      (⟨.Call (some 46) (.Fn 22) [.Shared ⟨17,[.Deref]⟩] [],68,z.request⟩,⟨code z,1⟩) := rfl
  simp only [Raw.step,atPC,cursor,Raw.dispatch,fetch,Raw.fetch,spent,show ¬ b.steps ≤ n by omega,
    show ¬ n+1 > b.steps by omega,decide_false,ite_false,Raw.locking,
    Bool.false_and,Bool.false_eq_true,Raw.plan,Raw.invoke,fn,bodyless]
  exact ⟨rfl,rfl,rfl⟩

theorem Ready.load (h : Ready p f body z v fd cap total) (src : Layout p f body z)
    (time : v.ctrl.ticks < b.steps) :
    Listener.Positive.load p b v = some (.atomic 2 3 (EchoCounter.op .poll
      (Listener.Positive.save p b v))) := by
  have seen : v.aux 17 = some (.shared (.atomic 2)) := by
    rcases h.held with saved|saved <;> rw [saved] <;> rfl
  have site : place Raw.machine v.ctrl.live.stack = 68 := by rw [h.ctrl]; rfl
  have poll : pollSite v = true := by rw [pollSite,h.ctrl,seen]; rfl
  have step := requestStep src.request body z time
  have move : spent Raw.machine b v.ctrl = false ∧
      (Raw.step Raw.machine p b {} v.ctrl).status = .running ∧
      (Raw.step Raw.machine p b {} v.ctrl).state.ticks = v.ctrl.ticks + 1 := by
    rw [h.ctrl]
    exact ⟨step.1,step.2.1,congrArg Raw.Config.ticks step.2.2⟩
  simp [Listener.Positive.load,h.running h.ctrl,h.atLimit,site,poll,src.request,
    h.writable src.word (by decide),h.writable src.flag (by decide),move.1,move.2.1,move.2.2,guard]

structure Loaded (p : Schema.Program) (f : Func) (body : Raw.Block) (z : Spans)
    (v : Mutex.Start) (fd : Int) (cap total : Nat) (x : Int) : Prop
    extends Live p f v fd cap total where
  ctrl : v.ctrl = atPC body z 1 v.ctrl.ticks
  word : (store v).locals[46]? = some (EchoCounter.word x)
  range : 0 ≤ x ∧ x < 2^64

theorem Ready.resume (h : Ready p f body z v fd cap total) (src : Layout p f body z)
    (time : v.ctrl.ticks < b.steps) (range : 0 ≤ x ∧ x < 2^64) :
    let u := Listener.Positive.resume p b v x
    Loaded p f body z u fd cap total x ∧ u.ctrl.ticks = v.ctrl.ticks + 1 ∧ u.aux = v.aux := by
  have install := (EchoCounter.installed (room h.data src.word) (EchoCounter.wordLive x)).2.1
  have fits : Raw.Full.fits p true 64 (.Int .U64) (EchoCounter.word x) = true := by
    change decide (0 ≤ x ∧ x < 2^64) = true
    exact decide_eq_true range
  have data := h.data.write (by decide : 23 ≤ 46) src.word fits (EchoCounter.wordFree x)
    (fun eq => False.elim (by omega))
  have move : (Raw.step Raw.machine p b {} v.ctrl).state = atPC body z 1 (v.ctrl.ticks+1) := by
    rw [h.ctrl]
    exact (requestStep src.request body z time).2.2
  exact ⟨⟨h.moved data _,move.trans (congrArg (atPC body z 1) (congrArg Raw.Config.ticks move).symm),
    install,range⟩,congrArg Raw.Config.ticks move,rfl⟩

#print axioms Ready.load
#print axioms Ready.resume
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
