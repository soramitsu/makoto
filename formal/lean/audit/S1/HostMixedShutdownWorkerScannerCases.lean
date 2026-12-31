import HostMixedShutdownWorkerScannerReturn

/-! Isolate the two exact outcomes of the first parser call. Success
    carries the measured return state, preserving the lock allowance. -/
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


namespace Scan
open EchoFrameCall (headState awaitFrame checkOp frameOp)
open EchoStart (cursor)
variable {code : Raw.Block}

variable {bs : List UInt8}

def Room (p : Schema.Program) (g : Func) (b : Raw.Budget) (r : Positive.Suspended) :=
  ∀ d u, Nested.Trail p g b r.active.ctrl r.active.data.host d u →
    d.live.fid = 20 → spent Raw.machine b d = false

structure Restart (p : Schema.Program) (g : Func) (b : Raw.Budget) (r : Positive.Suspended)
    (w : Start) (x : Int) (body : EchoStart.Body) (inner : EchoHandoff.Inner)
    (t : Store) (j : Nat) : Prop where
  time : 27 ≤ j ∧ j ≤ b.steps
  typedAt : typed p g (workerStore w x t) = true
  trail : let v := resumed w x body inner t j
          Nested.Trail p g b r.active.ctrl r.active.data.host v.ctrl v.data.host
  path : ∃ n, Before p g b (7+n) (opened w body x t) (resumed w x body inner t j)

theorem restart (same : ∀ v, Raw.Represents bs v ↔ v = p)
    (ok : EchoFrameInput.verified bs = true) (localOK : Parser.check p = true)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (fn : frame.body = some code) (d : Child.Dispatch p g body z b duo x y q w)
    (h : Layout p g body sp b x y w) (check : types p = true) (result : resultType p = true)
    (read : Read w x y t) (startAt : typed p g t = true)
    (room : 27 ≤ b.steps) (depth : 2 < b.depth) :
    let r := frameState w x body inner frame code t
    ParserEntry p b w x y body frame inner code t r ∧
    (Room p g b r → ∃ j, Restart p g b r w x body inner t j) := by
  obtain ⟨parked,fit,path⟩ := descend h point fn d check read startAt room depth
  refine ⟨parked,?_⟩
  intro paid
  obtain ⟨c,u,trace,done⟩ := replay same ok localOK point fn d fit read depth
  rcases done with ⟨spent,actor,_⟩ | ⟨caller,below,memory⟩
  · have no := paid c u trace actor
    rw [spent] at no
    contradiction
  have space : 0 < w.data.host.calls.room := by rw [d.space];omega
  rw [returned space] at memory
  have control : c = ⟨Positive.pending body inner,w.ctrl.saved,c.ticks⟩ := by
    rw [← show c.live = Positive.pending body inner from caller,
      ← show c.saved = w.ctrl.saved from below]
  rw [memory,control] at trace
  obtain ⟨lo,hi,before⟩ := relay (j := c.ticks) point room path trace
  exact ⟨c.ticks,⟨lo,hi⟩,typedResult point result fit,trace,before⟩

#print axioms restart
end Scan
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
