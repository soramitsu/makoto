import HostWorkerSharedTwoTurns

/-! Traverse the ordinary worker instructions with the machine that
    performs the shared-memory search. Count loop administration
    in the search offset, including steps that cost no source tick. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

namespace Walk
variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y : Int} {b : Raw.Budget} {loc : Nat → Span}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}
    {counter : EchoCounter.Site → Stmt} {t : Store}
    {frame sender : Func} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {c d e : Config} {m u v : Mem} {n r : Nat}

structure Segment (p : Schema.Program) (g : Func) (b : Raw.Budget) (n : Nat)
    (c : Config) (m : Mem) (d : Config) (u : Mem) : Prop where
  steps : ∀ fuel z s, run p g b fuel d u = some (z,s) → run p g b (n+fuel) c m = some (z,s)
  search : ∀ fuel turn, find p g b (n+fuel) turn c m = find p g b fuel (turn+n) d u

theorem Segment.chain (a : Segment p g b n c m d u) (h : Segment p g b r d u e v) :
    Segment p g b (n+r) c m e v := by
  constructor
  · intro fuel z s ran
    rw [Nat.add_assoc]
    exact a.steps _ _ _ (h.steps _ _ _ ran)
  intro fuel turn
  rw [Nat.add_assoc,a.search,h.search,Nat.add_assoc]

theorem step {a : Raw.Advice} (shape : alignedService p g b c m = true)
    (free : c.ticks < b.steps) (early : Raw.Full.place Raw.machine c.live.stack < 47)
    (hit : effectAt Raw.machine eng p g m c.live.stack = .ok ⟨u,a,none⟩)
    (go : (Raw.step Raw.machine p b a c).status = .running ∧
      (Raw.step Raw.machine p b a c).state = d) :
    Segment p g b 1 c m d u := by
  have room : spent Raw.machine b c = false := by
    unfold spent
    split <;> simp [Nat.not_le.mpr free]
  constructor
  · intro fuel z s ran
    unfold alignedService at shape
    rw [Nat.add_comm,run]
    simp only [shape,room,Bool.not_false,Bool.and_self,guard,ite_true,Option.bind_eq_bind,
      pure,Option.bind_some,hit,go.1,go.2,ran]
  intro fuel turn
  rw [Nat.add_comm,find]
  have off : Raw.Full.place Raw.machine c.live.stack ≠ 47 := by omega
  have next : Raw.Full.place Raw.machine c.live.stack ≠ 52 := by omega
  have last : Raw.Full.place Raw.machine c.live.stack ≠ 53 := by omega
  simp only [room,Bool.not_false,guard,ite_true,Option.bind_eq_bind,pure,Option.bind_some]
  split
  · simp only [hit,go.1,go.2]
  simp only [hit,go.1,go.2]

#print axioms Segment.chain
#print axioms step
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
