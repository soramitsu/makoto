import EchoStartHandoff
import EchoFrameCallCode
import HostWriteSet

namespace Makoto.S1.Raw.Full.Goal.EchoHandoff
open Schema HostLive HostBuffers
open EchoReceive (Free InputsOK put putOther Caller Trace)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

/-- Instructions which execute locally, or a marked host operation with
    its full touched list. Direct calls with a child frame are excluded. -/
def inlineStep (p : Schema.Program) (k : StmtKind) : Bool :=
  match k with
  | .Call .. => Machine.marked p k
  | .Return .. => false
  | _ => true

def protects (p : Schema.Program) (i : Nat) (k : StmtKind) : Prop :=
  inlineStep p k = true ∧ i ∉ Calls.touched k

variable {p : Schema.Program} {i : Nat} {k : StmtKind} {f : Func}
  {obs : Machine.Obs} {x y z : Machine.Memory obs} {a : Advice}

private theorem inside {s : Calls.State} {d : Calls.Change}
    (plain : inlineStep p k = true) (unmarked : Machine.marked p k ≠ true)
    (quiet : i ∉ Calls.touched k) (ok : Calls.perform p s k = .ok d) :
    Calls.Same i s.live.store d.data.live.store := by
  rw [Calls.perform,bindOk] at ok
  obtain ⟨g,_,go⟩ := ok
  rw [bindOk] at go
  obtain ⟨_,_,go⟩ := go
  cases k with
  | Call => exact (unmarked plain).elim
  | Return => contradiction
  | _ =>
    simp only [bindOk,pureOk] at go
    obtain ⟨out,ran,rfl⟩ := go
    exact Calls.insideSame quiet ran

theorem unchanged (ok : Machine.perform p x k = .ok ⟨y,a,none⟩)
    (safe : protects p i k) : Calls.Same i x.calls.live.store y.calls.live.store := by
  rw [Machine.perform] at ok
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i _ _ ran
    cases ok
    exact (outsideCall safe.2 ran).1
  · rename_i unmarked
    cases call : Calls.perform p x.calls k with
    | error => rw [call] at ok; contradiction
    | ok d =>
      rw [call] at ok
      rw [Machine.ordinary] at ok
      have e := congrArg (fun q : Machine.Change obs => q.data.calls.live.store) (Except.ok.inj ok)
      change d.data.live.store = y.calls.live.store at e
      rw [← e]
      exact inside safe.1 unmarked safe.2 call

theorem traceFrame {ops : List (Nat × StmtKind × Advice)} (run : Trace p ops x y)
    (quiet : ∀ op ∈ ops, protects p i op.2.1) :
    Calls.Same i x.calls.live.store y.calls.live.store := by
  induction run with
  | done => exact ⟨rfl,rfl⟩
  | step first _ ih =>
    have now := unchanged first (quiet _ (.head _))
    have later := ih fun _ mem => quiet _ (.tail _ mem)
    exact ⟨later.1.trans now.1,later.2.trans now.2⟩

theorem receiveFrame {sp : Span} {exit : Bool} (decl : EchoReceive.declared p f = true)
    (trace : Trace p (EchoReceive.path sp exit) x y) (slot : i ≠ 4) (bound : i < 10)
    (skip : i ≠ 5) : Calls.Same i x.calls.live.store y.calls.live.store := by
  have marked : Machine.marked p EchoReceive.kind = true := by
    simp only [EchoReceive.declared,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at decl
    obtain ⟨_,g,found,⟨op,_⟩,_⟩ := decl
    simp [Machine.marked,EchoReceive.kind,found,(HostDispatch.metadataIff.mp op).1]
  apply traceFrame trace
  intro op mem
  cases exit <;>
    simp only [EchoReceive.path,EchoReceive.beginOps,EchoReceive.continueOps,Bool.false_eq_true,
      ite_false,ite_true,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at mem
  case' false => rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  case' true => rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
      refine ⟨by first | exact marked | rfl,?_⟩
      simp [EchoReceive.kind,EchoReceive.args,EchoReceive.remaining,EchoReceive.stop,EchoReceive.total,
        Calls.touched,Calls.taken,Calls.moved,Calls.claimed] <;> omega

#print axioms receiveFrame
end Makoto.S1.Raw.Full.Goal.EchoHandoff
