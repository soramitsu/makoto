import HostMixedShutdownWorkerExitInspect

/-! The statements after the mutex and before the atomic increment
    are still ordinary search steps. Neither boundary may be skipped. -/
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


namespace Exit
open EchoStart (cursor)
variable {ticks : Nat} {stop : Bool} {got sent : Int}

theorem localStep {a : Raw.Advice} (shape : alignedService p g b c m = true)
    (free : c.ticks < b.steps) (early : 47 < Raw.Full.place Raw.machine c.live.stack ∧ Raw.Full.place Raw.machine c.live.stack < 52)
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

variable {code : Raw.Block} {i pc tick : Nat} {k : StmtKind} {a : Raw.Advice}
    {tail stack : Raw.Spine Raw.Window} {saved : EchoStart.Saved}

theorem instruction (atOp : code[i]? = some ⟨k,pc,sp⟩)
    (before : 47 < pc ∧ pc < 52) (room : tick+1 ≤ b.steps)
    (ok : alignedService p g b (EchoStart.cursor saved tick (.block ⟨code,i⟩ :: tail)) m = true)
    (hit : Machine.perform p m k = .ok ⟨u,a,none⟩)
    (quiet : a.moreTasks = false)
    (go : let line := EchoStart.cursor saved (tick+1) (.block ⟨code,i+1⟩ :: tail)
      let next := Raw.act Raw.machine b line (Raw.plan p a ⟨k,pc,sp⟩)
      next.status = .running ∧ next.state = EchoStart.cursor saved (tick+1) stack) :
    Segment p g b 1 (EchoStart.cursor saved tick (.block ⟨code,i⟩ :: tail)) m
      (EchoStart.cursor saved (tick+1) stack) u := by
  apply localStep (a := a) ok room
  · simp only [EchoStart.cursor,Raw.Full.place,Raw.machine,Raw.advance,atOp]
    exact before
  · simp only [EchoStart.cursor,effectAt,Raw.machine,Raw.advance,atOp,Option.map_some]
    exact hit
  simp only [EchoStart.cursor,Raw.step,Raw.dispatch,Raw.machine,Raw.advance,atOp,
    Option.map_some,Raw.fetch,quiet,Bool.and_false,Bool.false_eq_true,ite_false,
    Nat.not_lt_of_ge room]
  exact go

#print axioms localStep
#print axioms instruction
end Exit
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
