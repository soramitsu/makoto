import HostReserveRun
import HostLocalReplayStep
import EchoRecordCall

/-! A successful return from the recording callback must contain the
    same counters for every tape and allocation oracle. Replay the
    ordinary instructions under an arbitrary input cursor and the
    unchanged surrounding host state. -/
namespace Makoto.S1.EchoLock.Record.RequestRun
open Schema Raw Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {fp gp : Spans} {s t : Store}
  {r x y : Int} {v : V} {b : Raw.Budget} {n ticks room : Nat}
  {obs : Machine.Obs} {a : HostBox.Request obs} {stock : List Nat}
  {c d : C} {u w : State} {adv : Raw.Advice}
  {up : Raw.Frame Raw.Block} {k : K} {caller : Calls.Act}

def wrap (a : HostBox.Request obs) (stock : List Nat) (u : State) : HostBox.Memory obs :=
  ⟨⟨LocalReplay.liftState u a.input 0,a.world,a.tape⟩,a.next,stock⟩

def Returns (a : HostBox.Request obs) (stock : List Nat) (p : Schema.Program)
    (f : Func) (c : C) (u : State) (v : V) : Prop :=
  ∀ n out, drive source (HostReserve.engine obs a.oracle) p f a.budget n c (wrap a stock u) =
    .success out → out.value = Full.unit ∧ out.memory.host.calls.live.store.locals[0]? = some v

def LocalOp (p : Schema.Program) (op : StmtKind) : Prop :=
  LocalReplay.plain p op = true ∧ HostReserve.marked p op = false ∧
  HostBox.marked p op = false ∧ Machine.marked p op = false

theorem lift (fn : Func) {stmt : Stmt} {z : Calls.Change} (ok : LocalOp p stmt.kind)
    (run : Calls.perform p u stmt.kind = .ok z) :
    HostReserve.perform a.oracle p (wrap a stock u) stmt.kind =
      .ok ⟨wrap a stock z.data,z.advice,z.result⟩ := by
  have lifted := LocalReplay.effect (p := p) (f := fn) (sp := [.block (Raw.machine.start [stmt])])
    (s := u) (d := z) ok.1 run a.input 0
  change Calls.perform p (LocalReplay.liftState u a.input 0) stmt.kind =
    .ok (LocalReplay.liftReply z a.input 0) at lifted
  simp only [HostReserve.perform,HostBox.perform,Machine.perform,ok.2.1,ok.2.2.1,ok.2.2.2,
    Bool.false_eq_true,if_false]
  unfold wrap
  rw [lifted]
  rfl

theorem before
    (eff : effectAt source (HostReserve.engine obs a.oracle) p f (wrap a stock u) c.live.stack =
      .ok {data := wrap a stock w,advice := adv})
    (step : spent source a.budget c = false →
      (Raw.step source p a.budget adv c).status = .running ∧
      (Raw.step source p a.budget adv c).state = d)
    (rest : Returns a stock p f d w v) : Returns a stock p f c u v := by
  intro n out run
  cases n with
  | zero => contradiction
  | succ n =>
    rw [drive] at run
    dsimp only at run
    cases paid : spent source a.budget c with
    | true => rw [paid] at run; contradiction
    | false =>
      obtain ⟨running,next⟩ := step paid
      simp only [paid,Bool.false_eq_true,if_false,eff,running,next] at run
      split at run <;> try contradiction
      cases later : drive source (HostReserve.engine obs a.oracle) p f a.budget n d (wrap a stock w) with
      | rejected => rw [later] at run; contradiction
      | success z =>
        rw [later] at run
        cases run
        exact rest n z later

#print axioms lift
#print axioms before
end Makoto.S1.EchoLock.Record.RequestRun
