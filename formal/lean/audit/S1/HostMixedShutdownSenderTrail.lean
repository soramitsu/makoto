import HostMixedShutdownWorkerScannerCases
import HostCellNestedSender

/-! Real sender steps carry the host tape and the live control
    stack. Retain every event up to the caller return or the first
    instruction that would consume an unavailable tick. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g sender : Func} {worker b : Raw.Budget}
    {c d e : Config} {m u v : Mem} {a : Raw.Advice} {x : Nested.Stack}

inductive Trail (p : Schema.Program) (g : Func) (worker : Raw.Budget) :
    Config → Mem → Config → Mem → Prop
  | here (c : Config) (m : Mem) : Trail p g worker c m c m
  | next {c d e : Config} {m u v : Mem} {a : Raw.Advice}
      (ready : alignedService p g worker c m = true) (actor : c.live.fid = 5)
      (room : spent Raw.machine worker c = false)
      (hit : effectAt Raw.machine eng p g m c.live.stack = .ok ⟨u,a,none⟩)
      (go : (Raw.step Raw.machine p worker a c).status = .running)
      (same : (Raw.step Raw.machine p worker a c).state = d)
      (rest : Trail p g worker d u e v) : Trail p g worker c m e v

def Room (p : Schema.Program) (g : Func) (b : Raw.Budget) (c : Config) (m : Mem) :=
  ∀ d u, Trail p g b c m d u → d.live.fid = 5 → spent Raw.machine b d = false

def Result (p : Schema.Program) (g : Func) (worker : Raw.Budget) (x : Nested.Stack)
    (c : Config) (m t : Mem) : Prop :=
  ∃ d u, Trail p g worker c m d u ∧
    ((spent Raw.machine worker d = true ∧ d.live.fid = 5 ∧ d.saved = x.caller::x.below) ∨
      (d.live = x.caller ∧ d.saved = x.below ∧ x.offset < d.ticks ∧ u = t))

theorem ordinary (ready : alignedService p g worker c m = true) (actor : c.live.fid = 5)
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
    actor,show (5 == (7 : Nat)) = false by decide,Bool.false_eq_true,if_false,hit,go,same]

theorem Trail.segment (h : Trail p g worker c m e v) :
    ∃ n, Segment p g worker n c m e v ∧ n + Raw.rank worker e ≤ Raw.rank worker c := by
  induction h with
  | here =>
    refine ⟨0,⟨?_,?_⟩,by omega⟩
    · intro fuel z s ran
      rw [Nat.zero_add]
      exact ran
    intro fuel turn
    rw [Nat.zero_add,Nat.add_zero]
  | @next c d e m u v a ready actor room hit go same _ ih =>
    obtain ⟨n,path,rank⟩ := ih
    have shorter := Raw.decreases Raw.machine p worker a c (by rw [go];rfl)
    rw [same] at shorter
    exact ⟨1+n,(ordinary ready actor room hit go same).chain path,by omega⟩

theorem Trail.inTime (h : Trail p g worker c m d u) (start : c.ticks ≤ worker.steps) :
    c.ticks ≤ d.ticks ∧ d.ticks ≤ worker.steps := by
  induction h with
  | here => exact ⟨Nat.le_refl _,start⟩
  | next _ _ room _ go same _ ih =>
    have now := Scan.Nested.clock start room go
    rw [same] at now
    exact ⟨Nat.le_trans now.1 (ih now.2).1,(ih now.2).2⟩

#print axioms ordinary
#print axioms Trail.segment
#print axioms Trail.inTime
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
