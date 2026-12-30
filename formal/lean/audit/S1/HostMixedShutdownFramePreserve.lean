import HostMixedShutdownFrameStatements
import HostMixedShutdownFrameHead
import HostMixedShutdownFrameAdmin

/-! Every recorded parser state has the slot information required at
    its current command. The state before the first command only needs
    the checked limit and the real saved caller. -/
namespace Makoto.S1.Raw.EchoBudget.Guards.FrameLoop
open Schema Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g f : Func} {x y z : Tag}
    {s t : Store} {m u : Mem} {a : Advice} {b : Budget}
    {k : StmtKind} {i j n : Nat} {sp : Span} {d e : Full.Change}
    {h r : Watch} {c v : Config Block} {xs ys body : Raw.Block}
    {tail : Spine Block} {l : Loop}

theorem preserve (move : Event p g b c m h a v u r) (atStart : At p f c m h) :
    Future p f v u r := by
  obtain ⟨slot,lower,x,shape,facts⟩ := atStart
  generalize eq : c.live.stack = k at shape
  cases shape with
  | done =>
    have impossible := move.hit
    rw [eq] at impossible
    contradiction
  | next flow rest =>
    cases flow with
    | nil => exact pop move slot lower eq rest facts
    | next flat rule remain =>
      exact linearStep move slot lower eq flat rule (.next remain rest) facts
    | branch stable left right remain =>
      exact choose move slot lower eq stable left right (.next remain rest) facts
    | loop test iter remain =>
      exact push move slot lower eq test iter (.next remain rest) facts
    | ret => exact ret move lower eq
  | top ok rest => exact beginHead move slot lower eq ok rest facts
  | head ok rest => exact head move slot lower eq ok rest facts
  | body ok rest => exact again move slot lower eq ok rest facts

theorem invariant {first last : Config Window} {w : Mem} {initial : Watch}
    (prior : At p f (erase machine first) w initial)
    (past : Recorded p g b first w initial last m h)
    (actor : last.live.fid = 20) : At p f (erase machine last) m h := by
  induction past with
  | begin => exact prior
  | extend _ old hit go same seen ih =>
    exact preserve (event old hit go same seen) (ih old) actor

#print axioms preserve
#print axioms invariant
end Makoto.S1.Raw.EchoBudget.Guards.FrameLoop
