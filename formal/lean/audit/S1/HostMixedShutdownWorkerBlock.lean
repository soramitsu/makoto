import HostMixedShutdownWorkerPath

/-! Use the next source instruction and the actual machine reply to
    advance over one block instruction before synchronization. -/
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

variable {code : Raw.Block} {i pc tick : Nat} {k : StmtKind} {a : Raw.Advice}
    {tail stack : Raw.Spine Raw.Window} {saved : EchoStart.Saved}

theorem instruction (atOp : code[i]? = some ⟨k,pc,sp⟩)
    (before : pc < 47) (room : tick+1 ≤ b.steps)
    (ok : alignedService p g b (EchoStart.cursor saved tick (.block ⟨code,i⟩ :: tail)) m = true)
    (hit : Machine.perform p m k = .ok ⟨u,a,none⟩)
    (quiet : a.moreTasks = false)
    (go : let line := EchoStart.cursor saved (tick+1) (.block ⟨code,i+1⟩ :: tail)
      let next := Raw.act Raw.machine b line (Raw.plan p a ⟨k,pc,sp⟩)
      next.status = .running ∧ next.state = EchoStart.cursor saved (tick+1) stack) :
    Segment p g b 1 (EchoStart.cursor saved tick (.block ⟨code,i⟩ :: tail)) m
      (EchoStart.cursor saved (tick+1) stack) u := by
  apply step (a := a) ok room
  · simp only [EchoStart.cursor,Raw.Full.place,Raw.machine,Raw.advance,atOp]
    exact before
  · simp only [EchoStart.cursor,effectAt,Raw.machine,Raw.advance,atOp,Option.map_some]
    exact hit
  simp only [EchoStart.cursor,Raw.step,Raw.dispatch,Raw.machine,Raw.advance,atOp,
    Option.map_some,Raw.fetch,quiet,Bool.and_false,Bool.false_eq_true,ite_false,
    Nat.not_lt_of_ge room]
  exact go

theorem flat (atOp : code[i]? = some ⟨k,pc,sp⟩)
    (before : pc < 47) (room : tick+1 ≤ b.steps)
    (ok : alignedService p g b (EchoStart.cursor saved tick (.block ⟨code,i⟩ :: tail)) m = true)
    (hit : Machine.perform p m k = .ok {data := u})
    (go : Raw.plan p {} ⟨k,pc,sp⟩ = .next) :
    Segment p g b 1 (EchoStart.cursor saved tick (.block ⟨code,i⟩ :: tail)) m
      (EchoStart.cursor saved (tick+1) (.block ⟨code,i+1⟩ :: tail)) u := by
  apply instruction atOp before room ok hit rfl
  rw [go]
  exact ⟨rfl,rfl⟩

#print axioms instruction
#print axioms flat
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
