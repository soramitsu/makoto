import HostMixedShutdownSenderLoopFlow
import HostMixedShutdownGuardsInside

/-! Erase windows only via the proved raw and full-machine
    simulations, retaining the actual effects and watch decisions. -/
namespace Makoto.S1.Raw.EchoBudget.Guards.SendLoop
open Schema Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g f : Func} {x y z : Tag}
    {s t : Store} {m u : Mem} {a : Advice} {b : Budget}
    {k : StmtKind} {i j n len : Nat} {sp : Span} {d e : Full.Change}
    {h r : Watch} {c v : Config Block} {xs ys body : Raw.Block}
    {tail : Spine Block} {l : Loop}



structure Event (p : Schema.Program) (g : Func) (b : Budget)
    (c : Config Block) (m : Mem) (h : Watch) (a : Advice)
    (v : Config Block) (u : Mem) (r : Watch) : Prop where
  actor : c.live.fid = 5
  hit : effectAt source Continuous.eng p g m c.live.stack = .ok ⟨u,a,none⟩
  go : (Raw.step source p b a c).status = .running
  state : (Raw.step source p b a c).state = v
  seen : h.check p c m.calls.live.store a = some r

theorem event {c v : Config Window} (actor : c.live.fid = 5)
    (hit : effectAt machine Continuous.eng p g m c.live.stack = .ok ⟨u,a,none⟩)
    (go : (Raw.step machine p b a c).status = .running)
    (same : (Raw.step machine p b a c).state = v)
    (seen : h.check p (erase machine c) m.calls.live.store a = some r) :
    Event p g b (erase machine c) m h a (erase machine v) u r := by
  refine ⟨actor,?_,?_,?_,seen⟩
  · change effectAt source _ _ _ _ (c.live.stack.map (eraseCont machine)) = _
    rw [(fetching ..).1]
    exact hit
  · rw [← simulation]
    exact go
  rw [← simulation,← same]
  rfl

def line (c : Config Block) (xs : Block) (tail : Spine Block) :=
  ({c with live := {c.live with stack := .block xs :: tail,waited := false},ticks := c.ticks+1} :
    Config Block)

variable {stmt : Stmt}

theorem Event.command (move : Event p g b c m h a v u r)
    (atOp : c.live.stack = .block (stmt::xs)::tail) (free : locking stmt = false) :
    HostLive.Machine.perform p m stmt.kind = .ok ⟨u,a,none⟩ ∧
    (act source b (line c xs tail) (plan p a stmt)).status = .running ∧
    (act source b (line c xs tail) (plan p a stmt)).state = v ∧
    r = h.change 5 (plan p a stmt) := by
  obtain ⟨actor,hit,go,state,seen⟩ := move
  rw [atOp] at hit
  simp only [Raw.step,dispatch,atOp,source,uncons,fetch,free,Bool.false_and,
    Bool.false_eq_true,ite_false] at go state
  split at go
  · contradiction
  · rename_i enough
    rw [if_neg enough] at state
    simp only [Watch.check,atOp,actor,free,Bool.false_and,Bool.false_eq_true,ite_false,
      Option.pure_def,Option.some.injEq] at seen
    exact ⟨hit,go,state,seen.symm⟩

#print axioms event
#print axioms Event.command
end Makoto.S1.Raw.EchoBudget.Guards.SendLoop
