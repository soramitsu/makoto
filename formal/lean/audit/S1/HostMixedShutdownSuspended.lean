import HostMixedShutdownJoint

/-! Keep the pre-park frame while waiting. The suspended cursor at site 73 advances only after delivery into slot 48. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
variable {p : Schema.Program} {f : Func} {body : Raw.Block} {fd x : Int}
    {cap total level minimum slice : Nat} {worker caller b : Raw.Budget}
    {o : Heap.Oracle} {v w a : Mutex.Start} {m base : Mutex.Machine}
    {t s r : Mutex.Table} {out : PoolState emptyObs}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
open Listener.Positive (codes)
variable {j u : Signal.Joint} {k : Signal.Choice} {now : Nat} {z : Spans}
    {yes : Bool} {value : Raw.Full.Value}

open Mutex.Accept
open Listener.Positive (deliver retrySites)

def suspended (p : Schema.Program) (level minimum slice : Nat) (j : Signal.Joint) :
    Option Mutex.Start := do
  guard (decide (j.main.wait = .park none))
  let some (.live 10 v) := j.pool.tasks.read 1 | none
  let c ← Listener.Positive.park p (time level minimum slice v) v
  return {v with ctrl := c}

def paused (body : Raw.Block) (z : Spans) (v : Mutex.Start) :=
  {v with ctrl := atPC body z 4 (v.ctrl.ticks+1)}

theorem suspendedAt (h : Pending p (time level minimum slice v) f body z v fd cap total)
    (live : j.pool.tasks.read 1 = some (.live 10 v)) (wait : j.main.wait = .park none) :
    let a := paused body z v
    suspended p level minimum slice j = some a ∧
    Again.atPC a = 73 ∧ a.ctrl.ticks = v.ctrl.ticks+1 ∧
    a.data = v.data ∧ a.aux = v.aux ∧
    Listener.Positive.Switched p (time level minimum slice v) v a.ctrl := by
  refine ⟨?_,rfl,rfl,rfl,rfl,Listener.Positive.switched h.switch⟩
  simp [suspended,wait,live,h.switch,guard,paused]

theorem continuation (h : Pending p b f body z v fd cap total)
    (next : Retake p b f body z v w fd cap total value) :
    let a := paused body z v
    let written := deliver a a.ctrl value
    Again.atPC written = 73 ∧ written.ctrl.ticks = v.ctrl.ticks+1 ∧
    written.aux = v.aux ∧ Raw.Full.assign (store a) ⟨48,[]⟩ value = some (store written) ∧
    runPathAt b p f retrySites written = some w ∧
    Again.atPC w = 68 ∧ w.ctrl.ticks = written.ctrl.ticks+2 ∧ w.aux = v.aux ∧
    (store w).locals[48]? = some value ∧ (store w).locals[49]? = some value := by
  intro a written
  have retry := Listener.Positive.retried next.awake
  obtain ⟨g,c,fn,sw,write,ran⟩ := retry.trace
  rw [next.ready.base.caller.fn] at fn
  cases fn
  have selected := (Listener.Positive.switched h.switch).next
  have eq := sw.next.symm.trans selected
  subst c
  exact ⟨rfl,rfl,rfl,write,ran,retry.site.1,next.elapsed,next.held,retry.result⟩

theorem waiting (h : Pending p (time level minimum slice v) f body z v fd cap total)
    (live : j.pool.tasks.read 1 = some (.live 10 v))
    (id : j.main.id = 1) (active : Cooperative.Active j.main)
    (no : j.main.cancelled = false) (empty : j.main.permit = false)
    (worker : Raw.Budget) (m : Mutex.Machine) (now : Nat) (yes : Bool) :
    let u : Signal.Joint := ⟨j.pool,{j.main with wait := .park none}⟩
    step p level minimum slice worker m j now (.select 1 yes) = some u ∧
    Signal.Slept p (time level minimum slice v) j u ∧
    suspended p level minimum slice u = some (paused body z v) ∧
    ∀ later grant, step p level minimum slice worker m u later (.select 1 grant) = none := by
  intro u
  have sleep : Signal.sleep p (time level minimum slice v) j now = some u := by
    simp [Signal.sleep,live,Listener.Positive.sleep,id,active.1,active.2.1,active.2.2,h.switch,
      Cooperative.park,no,empty,guard,u]
  exact ⟨by rw [atPark live h.site,active.2.1]; exact sleep,Signal.slept sleep,
    (suspendedAt (j := u) h live rfl).1,fun _ _ => blocked (j := u) live h.site rfl⟩

#print axioms suspendedAt
#print axioms continuation
#print axioms waiting
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
