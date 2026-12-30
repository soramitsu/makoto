import HostMixedObservationWorkerCycle
import HostTaskGrowthAccept

/-! Allocation and reservation preserve the host tape. A path used
    to admit a connection can consume at most one answer per step,
    even if it runs through several host calls. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex (Start)
open Mutex (generic)
open Mutex.Accept (runPathAt)
variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {n : Nat}
    {q w : Start} {o : Heap.Oracle} {worker : Raw.Budget} {a : HostBox.Request emptyObs}
    {m : Mutex.Machine} {act : Mutex.Act} {kind : Tasks.Kind}
variable {s : HostBox.Memory emptyObs} {d : HostBox.Change emptyObs}
    {stmt : StmtKind} {stack : Raw.Spine Raw.Window} {xs : List Nat}

theorem reserveTape (ok : HostReserve.perform o p s stmt = .ok d) :
    d.data.host.tape = s.host.tape ∨ d.data.host.tape = Machine.tail s.host.tape := by
  unfold HostReserve.perform at ok
  split at ok
  · split at ok <;> cases ok
    exact .inl rfl
  unfold HostBox.perform at ok
  split at ok
  · split at ok <;> cases ok
    exact .inl rfl
  cases performed : Machine.perform p s.host stmt with
  | error why => rw [performed] at ok; cases ok
  | ok answer =>
    rw [performed] at ok
    cases ok
    exact workerPerform performed

theorem genericTape (ok : effectAt Raw.machine (generic o) p f s stack = .ok d) :
    d.data.host.tape = s.host.tape ∨ d.data.host.tape = Machine.tail s.host.tape := by
  cases stack with
  | nil => contradiction
  | cons a tail =>
    cases a with
    | block cursor =>
      simp only [effectAt] at ok
      split at ok
      · exact reserveTape ok
      · cases ok; exact .inl rfl
    | loop _ phase _ =>
      cases phase with
      | head =>
        simp only [effectAt,generic,HostReserve.engine,HostBox.engine,Machine.engine,
          Machine.ordinary] at ok
        split at ok <;> cases ok
        exact .inl rfl
      | top | body => cases ok; exact .inl rfl

theorem pathSuffix (ok : runPathAt b p f xs q = some w) :
    ∃ k ≤ xs.length, w.data.host.tape = fun j => q.data.host.tape (k+j) := by
  induction xs generalizing q with
  | nil => cases ok; exact ⟨0,Nat.le_refl _,by simp⟩
  | cons i xs ih =>
    rw [runPathAt] at ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> try contradiction
    rename_i d did
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,next⟩ := ok
    obtain ⟨k,le,eq⟩ := ih next
    change w.data.host.tape = fun j => d.data.host.tape (k+j) at eq
    rw [List.length_cons]
    rcases genericTape did with kept | consumed
    · exact ⟨k,by omega,by rw [eq,kept]⟩
    refine ⟨k+1,by omega,?_⟩
    rw [eq,consumed]
    funext j
    simp only [Machine.tail]
    rw [show k+j+1 = k+1+j by omega]

theorem Stable.path (h : Stable q) (ok : runPathAt b p f xs q = some w) : Stable w := by
  obtain ⟨_,_,suffix⟩ := pathSuffix ok
  exact h.suffix suffix

theorem Stable.admission (h : Stable q) (ok : Growth.admission p q = some w) : Stable w := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,steps⟩ := Growth.admitted ok
  exact h.path steps.checked.1

theorem Closed.connected (h : Closed m) (p : Schema.Program) : Closed (Growth.connected p m) := by
  apply closed.mpr
  intro q stable
  simp only [Growth.connected]
  split
  next ok => exact (stable.admission ok).next
  exact closed.mp h q stable

#print axioms reserveTape
#print axioms genericTape
#print axioms pathSuffix
#print axioms Stable.path
#print axioms Stable.admission
#print axioms Closed.connected
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
