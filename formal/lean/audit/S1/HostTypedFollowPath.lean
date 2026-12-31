import HostTypedReleaseMain

/-! A runnable Echo worker has a checked store even before its next
    selection. Dispatch checks each actual ordinary prefix, including
    the paths leading to either form of retirement. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept Mutex.Accept.Continuous
open Mutex.Accept.WorkerTurn (Config Mem)
namespace Workers.Frames

variable {p : Schema.Program} {worker caller : Raw.Budget} {q v w : Mutex.Start} {f : Func}
    {n i j tag level minimum slice : Nat} {r t : Mutex.Table} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs} {o : Heap.Oracle}

def Clear (q : Mutex.Start) : Prop := eng.books q.data.host = []

def Observed (p : Schema.Program) (b : Raw.Budget) (q : Mutex.Start) :=
  Continuous.Active b q.ctrl q.data.host ∧ Calls.shape p q.data.host.calls = true

def Inspected (p : Schema.Program) (b : Raw.Budget) (q : Mutex.Start) :=
  ∃ f n y u, p.fns[7]? = some f ∧ Path p f b n q.ctrl q.data.host y u

theorem Inspected.observed (ok : Inspected p worker q) : Observed p worker q := by
  obtain ⟨_,_,_,_,_,path⟩ := ok
  exact ⟨path.beginAt,path.typed⟩

theorem signalled {z : Config} (ok : Signal.finish p worker q = some z) :
    Inspected p worker q := by
  obtain ⟨c,a,post,_⟩ := (Signal.finished ok).1
  obtain ⟨g,y,slot,path,_⟩ := post.reaches
  exact ⟨g,3,y,a,slot,path⟩

theorem inspected
    (live : Signal.action p worker q (Continuous.Rounds.action p worker q) ≠ .fault .invalid) :
    Inspected p worker q := by
  have notice (bad : Signal.action p worker q (.fault .invalid) ≠ .fault .invalid) :
      Inspected p worker q := by
    cases hit : Signal.finish p worker q with
    | none => simp [Signal.action,hit] at bad
    | some z => exact signalled hit
  unfold Continuous.Rounds.action at live
  split at live
  · unfold Continuous.dispatch at live
    split at live
    · rename_i d hit
      obtain ⟨g,slot,path⟩ := (Continuous.reached hit).path
      exact ⟨g,_,_,_,slot,path⟩
    exact notice live
  · split at live
    · rename_i d hit
      obtain ⟨_,_,g,_,_,_,_,slot,path,_⟩ := Continuous.located hit
      exact ⟨g,_,_,_,slot,path⟩
    exact notice live
  · split at live
    · rename_i done
      obtain ⟨z,hit⟩ := Option.isSome_iff_exists.mp done
      obtain ⟨_,_,_,_,g,c,a,_,_,_,_,slot,path,_⟩ := Continuous.returned hit
      exact ⟨g,4,c,a,slot,path⟩
    exact notice live
  exact notice live

def Prefixes (p : Schema.Program) (b : Raw.Budget) (q : Mutex.Start) :=
  ∀ n z u (g : Func), Raw.Full.Live Raw.machine eng p g b n q.ctrl q.data.host z u →
    Calls.shape p u.calls = true ∧ eng.books u = [] ∧
    n + Raw.rank b z ≤ Raw.rank b q.ctrl ∧
    ∀ d, effectAt Raw.machine eng p g u z.live.stack = .ok d →
      emitted eng d.result ++ eng.books d.data = []

theorem prefixes (ready : Observed p worker q) (free : Clear q) :
    Prefixes p worker q := by
  intro k z u g path
  have nodup : (eng.books q.data.host).Nodup := by rw [free]; simp
  obtain ⟨good,rank,next⟩ := preserved (Machine.lawful emptyObs) path ready.2 nodup
  have perm := good.2.1
  rw [free] at perm
  refine ⟨good.1,List.Perm.eq_nil perm,rank,?_⟩
  intro d ok
  have h := (next d ok).1
  rw [free] at h
  exact List.Perm.eq_nil h

#print axioms Inspected.observed
#print axioms signalled
#print axioms inspected
#print axioms prefixes
end Workers.Frames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
