import HostMixedShallowReady

/-! Recover the site and tick of the first attempt to enter the last
    frame. With both clocks funded this exact location rejects the
    actual shallower execution before the call can push a frame. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader
variable {p : Schema.Program} {obs : Machine.Obs} {f g : Schema.Func}
    {b u : Raw.Budget} {c z : Raw.Config Raw.Window}
    {s : Machine.Memory obs} {o : Heap.Oracle} {n k : Nat}
    {up : Calls.Nest.Parent} {m : Calls.State}
    {d : Machine.Change obs} {out : Machine.Nest.AnswerOf Raw.Window obs}

namespace Limit
variable {bs : List UInt8} {req : HostBox.Request obs} {r : Sample obs}

namespace Decision
open EchoParent (FailureSpans listenSite status)
open EchoReceive (putOther numberLive numberFree bitLive bitFree)
variable {x : Second obs} {s₀ : Store} {fd : Int} {i : Nat} {t : Schema.Ty}
    {v : Raw.Full.Value}
variable {q : Plan} {addr : Int} {cap : Nat}
variable {y : Trial obs}

namespace Shallow
open HostReserve.VC.Depth (boost)
variable {l t : HostBox.Memory obs} {a : HostBox.Change obs}
    {j : Constructor.Request} {rest : Driver obs}

def firstUse (p : Schema.Program) (f : Schema.Func) (b : Raw.Budget) (o : Heap.Oracle) :
    Nat → Raw.Config Raw.Window → HostBox.Memory obs → Option (Nat × Nat)
  | 0,_,_ => none
  | n+1,c,l =>
    match effectAt Raw.machine (engine obs o) p f l c.live.stack with
    | .error _ => none
    | .ok a =>
      if room a.data = 0 then some (Raw.Full.place Raw.machine c.live.stack,c.ticks+1)
      else firstUse p f b o n (Raw.step Raw.machine p b a.advice c).state a.data

theorem cut (ok : checked p = true) (depth : b.depth = u.depth+1)
    (path : Live Raw.machine (engine obs o) p f b k c l z t)
    (pos : room l ≠ 0) (sync : Calls.Synced u c (lower l).host.calls)
    (fuel : k < n) (time : z.ticks < u.steps)
    (miss : fits p f b o k c l = false) :
    ∃ site ticks, firstUse p f b o k c l = some (site,ticks) ∧
      Dispatch.eval p f u o n c (lower l) = .ordinary (.rejected .limit site ticks) := by
  induction path generalizing n with
  | here => contradiction
  | @more k c z left right d go tail ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      have early := Nat.lt_of_le_of_lt
        (Nat.le_trans (Sequence.later _) (beforeEnd tail)) time
      have enough : spent Raw.machine u c = false := by
        unfold spent
        split <;> simp [Nat.not_le.mpr early]
      have high : Go Raw.machine (engine obs o) p f b c (raised (lower left)) d := by
        rw [increase pos]
        exact go
      rw [firstUse,go.1]
      rw [Dispatch.eval,if_neg (Bool.eq_false_iff.mp enough)]
      by_cases empty : room d.data = 0
      · rw [effect (facts ok).2.1,increase pos,go.1]
        simp [empty,mixed,project]
      obtain ⟨hit,eq,aligned⟩ := projectStep ok sync depth enough high empty
      rw [fits,go.1] at miss
      simp [empty] at miss
      obtain ⟨site,ticks,bad,result⟩ := ih empty aligned (Nat.lt_of_succ_lt_succ fuel) time miss
      refine ⟨site,ticks,?_,?_⟩
      · simp only [if_neg empty,bad]
      have shape : (engine obs o).shape p f (lower d.data) = true := go.2.1
      simp only [hit,reduceChange,shape,ite_true,eq,go.2.2.1,go.2.2.2,result]
      rfl

def available (p : Schema.Program) (req : HostBox.Request obs) (r : Sample obs)
    (x : Second obs) :=
  fits p r.parent (ample req (listener r x)) req.oracle (Limit.cost r x)
    (beginAt r) (boot req r)

def location (p : Schema.Program) (req : HostBox.Request obs) (r : Sample obs)
    (x : Second obs) :=
  firstUse p r.parent (ample req (listener r x)) req.oracle (Limit.cost r x)
    (beginAt r) (boot req r)

theorem blocked (source : echo bs = some p) (ok : checked p = true)
    (id : req.fid = 10) (args : req.args = []) (two : req.budget.depth = 2)
    (h : Context p (tall req) r x q addr cap)
    (fuel : Limit.cost r x < req.fuel) (time : (listener r x).ticks < req.budget.steps)
    (miss : available p req r x = false) :
    ∃ site ticks, location p req r x = some (site,ticks) ∧
      Dispatch.read bs req = .ordinary (.rejected .limit site ticks) := by
  have run := h.first
  have dec := (Transcript.checked source).1
  have live : req.budget.depth ≠ 0 := by omega
  have slot : p.fns[req.fid]? = some r.parent := id.symm ▸ run.shape.caller
  have start : Raw.beginAt Raw.machine p req.fid = some (beginAt r) := by
    simp [Raw.beginAt,id,run.shape.caller,run.parent,beginAt,cursor]
  have prep : Calls.prepare p r.parent req.args = some r.frame := args.symm ▸ run.shape.ready
  have openStack : room (boot req r) ≠ 0 := by
    change req.budget.depth+1-1 ≠ 0
    omega
  have sync : Calls.Synced req.budget (beginAt r) (lower (boot req r)).host.calls := by
    rw [initial]
    exact ⟨rfl,by change req.budget.depth-1+0+1 = req.budget.depth;omega,
      rfl,by simp [beginAt,cursor]⟩
  have pair := readers (b := ample req (listener r x)) h id (Nat.lt_succ_self _) rfl
  simp only [Dispatch.read,EchoLock.decodeExact,dec,Dispatch.start,live,if_false,slot,start,prep]
  rw [← initial req r]
  exact cut ok rfl pair openStack sync fuel time miss

#print axioms cut
#print axioms blocked
end Shallow
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
