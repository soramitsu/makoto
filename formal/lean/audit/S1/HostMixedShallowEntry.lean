import HostMixedShallowReaders

/-! Use the actual input, caller frame, stock and source bytes.
    No evidence for a run on the smaller stack is an input. -/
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

theorem initial (req : HostBox.Request obs) (r : Sample obs) :
    lower (boot req r) = HostBox.start req r.parent r.frame := by
  simp [lower,boot,tall,HostBox.start,HostBox.initial,HostBox.visible,Calls.State.acts,trim,Calls.boot]

theorem entry (source : echo bs = some p) (ok : checked p = true)
    (id : req.fid = 10) (args : req.args = []) (two : req.budget.depth = 2)
    (run : Ran p (tall req) r)
    (path : Live Raw.machine (engine obs req.oracle) p r.parent (ample req z) k
      (beginAt r) (boot req r) z t)
    (next : req.budget.steps ≤ z.ticks → spent Raw.machine req.budget z = true)
    (d : Driver obs) :
    Runtime p req d (Dispatch.read bs req) ↔
    (k < req.fuel → z.ticks < req.budget.steps →
      fits p r.parent (ample req z) req.oracle k (beginAt r) (boot req r) = true →
      Runtime p req d (Dispatch.eval p r.parent req.budget req.oracle
        (req.fuel-k) z (lower t))) := by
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
  simp only [Dispatch.read,EchoLock.decodeExact,dec,Dispatch.start,live,if_false,slot,start,prep]
  rw [← initial req r]
  exact smaller ok rfl path openStack sync next

#print axioms initial
#print axioms entry
end Shallow
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
