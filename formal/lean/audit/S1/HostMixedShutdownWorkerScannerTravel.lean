import HostMixedShutdownWorkerScannerMemory

/-! Every ordinary step under the parked service is also a search
    step. Keep the actual events so budget proofs can replay guards. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Scan.Nested
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem)
set_option autoImplicit false
set_option maxHeartbeats 6700000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g frame : Func} {worker b : Raw.Budget}
    {x : Context} {c d e : Cursor} {m u v : Mem} {s t : Store} {a : Raw.Advice}

def real (x : Context) (c : Cursor) := Lift.embed 27 (x.caller::x.below) c

def Safe (p : Schema.Program) (g frame : Func) (worker : Raw.Budget) (x : Context) :=
  ∀ (c : Cursor) s, c.live.fid = 20 → c.live.unlock = false → typed p frame s = true →
    alignedService p g worker (real x c) (active x s) = true

inductive Trail (p : Schema.Program) (g : Func) (worker : Raw.Budget) :
    Cursor → Mem → Cursor → Mem → Prop
  | stop (c : Cursor) (m : Mem) : Trail p g worker c m c m
  | next {c d e : Cursor} {m u v : Mem} {a : Raw.Advice}
      (ready : alignedService p g worker c m = true) (actor : c.live.fid = 20)
      (room : spent Raw.machine worker c = false)
      (hit : effectAt Raw.machine eng p g m c.live.stack = .ok ⟨u,a,none⟩)
      (go : (Raw.step Raw.machine p worker a c).status = .running)
      (same : (Raw.step Raw.machine p worker a c).state = d)
      (rest : Trail p g worker d u e v) : Trail p g worker c m e v

theorem ordinary (ready : alignedService p g worker c m = true) (actor : c.live.fid = 20)
    (room : spent Raw.machine worker c = false)
    (hit : effectAt Raw.machine eng p g m c.live.stack = .ok ⟨u,a,none⟩)
    (go : (Raw.step Raw.machine p worker a c).status = .running)
    (same : (Raw.step Raw.machine p worker a c).state = d) :
    Segment p g worker 1 c m d u := by
  constructor
  · intro fuel z s ran
    unfold alignedService at ready
    rw [Nat.add_comm,run]
    simp only [ready,room,Bool.not_false,Bool.and_self,guard,ite_true,Option.bind_eq_bind,
      pure,Option.bind_some,hit,go,same,ran]
  intro fuel turn
  rw [Nat.add_comm,find]
  simp only [room,Bool.not_false,guard,ite_true,Option.bind_eq_bind,pure,Option.bind_some,
    actor,show (20 == (7 : Nat)) = false by decide,Bool.false_eq_true,if_false,hit,go,same]

theorem Trail.segment (h : Trail p g worker c m e v) :
    ∃ n, Segment p g worker n c m e v ∧ n + Raw.rank worker e ≤ Raw.rank worker c := by
  induction h with
  | stop =>
    refine ⟨0,⟨?_,?_⟩,by omega⟩
    · intro fuel z s ran
      rw [Nat.zero_add]
      exact ran
    intro fuel turn
    rw [Nat.zero_add,Nat.add_zero]
  | @next c d e m u v a ready actor room hit go same rest ih =>
    obtain ⟨n,path,rank⟩ := ih
    have shorter := Raw.decreases Raw.machine p worker a c (by rw [go];rfl)
    rw [same] at shorter
    exact ⟨1+n,(ordinary ready actor room hit go same).chain path,by omega⟩

def Result (p : Schema.Program) (g : Func) (worker : Raw.Budget) (x : Context)
    (c : Cursor) (m : Mem) (t : Store) : Prop :=
  ∃ d u, Trail p g worker c m d u ∧
    ((spent Raw.machine worker d = true ∧ d.live.fid = 20 ∧ d.saved = x.caller::x.below ∧
      ∃ s, u = active x s) ∨
      (d.live = x.caller ∧ d.saved = x.below ∧ u = back x t))

#print axioms ordinary
#print axioms Trail.segment
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Scan.Nested
