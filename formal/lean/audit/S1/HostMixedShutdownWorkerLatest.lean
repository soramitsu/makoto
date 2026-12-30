import HostMixedShutdownWorkerEarlierLock
import HostMixedShutdownWorkerEarlierCounter
import HostMixedShutdownWorkerArrivals

/-! Follow only the latest callback at each lock. The search
    returns the last counter state and the actual number of locks.
    The depth bound still refuses an unresolved prefix. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Early
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {c t : Config}
    {f : Func} {m u : Mem} {n i d k : Nat} {w : Start}

def longest (p : Schema.Program) (worker : Raw.Budget) :
    Nat → Start → Option (Continuous.Counter × Nat)
  | bound,w => do
    match ← locate p worker w with
    | .add i => return (← Continuous.counter p worker i w,0)
    | .retire => none
    | .lock i =>
      match bound with
      | 0 => none
      | k+1 =>
        let r ← Continuous.inspect p worker i w
        guard (r.request.id = 1)
        let (a,l) ← longest p worker k (Continuous.back r 23)
        return (a,l+1)
termination_by n _ => n

def Covers (rows : List Continuous.Counter) (a : Continuous.Counter) (d l : Nat) :=
  ∀ x ∈ rows, ∃ offset, d ≤ offset ∧ offset ≤ d + 2*l ∧
    offset ≤ a.before.ctrl.ticks ∧ x = atomic offset a

variable {a : Continuous.Counter} {l : Nat} {rows : List Continuous.Counter}

theorem Covers.more (h : Covers rows a (d+(23-k)) l) (low : 21 ≤ k) :
    Covers rows a d (l+1) := by
  intro x mem
  obtain ⟨offset,lo,hi,room,eq⟩ := h x mem
  exact ⟨offset,by omega,by omega,room,eq⟩

theorem Covers.join {ys zs : List Continuous.Counter} (x : Covers rows a d l)
    (y : Covers ys a d l) (z : Covers zs a d l) :
    Covers (rows ++ ys ++ zs) a d l := by
  intro v inside
  simp only [List.mem_append] at inside
  rcases inside with (left|mid)|right
  · exact x v left
  · exact y v mid
  · exact z v right

#print axioms Covers.more
#print axioms Covers.join

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Early
