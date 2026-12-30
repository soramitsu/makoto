import HostCellRelayEcho
import HostWorkerRecheck

/-! Establish a real shared-handle entry for Echo's closure and worker.
    The parent inputs specify the capture boundary, without assuming a
    listener history that reaches it. Both frames are built by dispatch. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {decl : Out}
    {c : Cells} {x y : Int} {b : Raw.Budget} {obs : Machine.Obs}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}

/-- The original socket and waiter fields at the spawn site. -/
def arguments (x y : Int) :=
  EchoReceive.put (Worker.Joint.Single.accepted 11 x) 21 (number y .U64)

theorem supplied [Meaning] (entry : Launch.inspect p = some (f,decl))
    (conn : 0 ≤ x) (signed : Raw.Data.inRange .I64 x = true)
    (tag : Raw.Data.inRange .U64 y = true) (c : Cells) :
    Launch.Delivered p f decl c x y := by
  have shared : EchoShared.check p = true := by
    simp only [Launch.inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
      Bool.and_eq_true] at entry
    exact entry.choose_spec.1.1
  exact Launch.delivers (s := arguments x y) entry
    ⟨rfl,rfl,conn,signed,tag,parentReady shared c signed tag⟩

structure Transfer (p : Schema.Program) (f g : Func) (decl : Out)
    (body : EchoStart.Body) (b : Raw.Budget) (c : Cells) (x y : Int)
    (z q w : Node obs) [Meaning] : Prop where
  issued : Launch.Delivered p f decl c x y
  raw : Child.spawn p b z c x y = some q
  call : Child.enter p b q = some w
  shared : Relay.dispatch p f 4 (Launch.versions f) (Launch.input f)
    (c.cloned x y) 35 14 captures 7 (Relay.echo c x y) b z = some (q,w)
  valid : Relay.Result p (c.cloned x y) (Relay.request c x y) 7 (Relay.echo c x y) b z q w
  carried : Child.Dispatch p g body z b c x y q w

theorem launch [Meaning] (entry : Launch.inspect p = some (f,decl))
    (point : EchoStart.Worker p g body sp)
    (conn : 0 ≤ x) (signed : Raw.Data.inRange .I64 x = true)
    (tag : Raw.Data.inRange .U64 y = true) (c : Cells) (z : Node obs)
    (step : 0 < b.steps) (depth : 1 < b.depth) :
    ∃ q w, Transfer p f g decl body b c x y z q w := by
  have sent := supplied entry conn signed tag c
  obtain ⟨q,w,made,call,d⟩ := Child.handoff sent point z b step depth
  have replay := Relay.echoExact point ⟨step,depth⟩ made call d
  have raw : Relay.dispatch p f 4 (Launch.versions f) (Launch.input f)
      (c.cloned x y) 35 14 captures 7 (Relay.echo c x y) b z = some (q,w) := by
    rw [Relay.dispatch,sent.issued]
    exact replay
  obtain ⟨_,_,check,pass⟩ := Relay.fromCheck raw
  rw [sent.issued] at check
  cases Option.some.inj check
  exact ⟨q,w,sent,made,call,raw,pass,d⟩

#print axioms supplied
#print axioms launch
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
