import HostMixedShutdownGuardsEffect

/-! Unwrap successful host operations that stay in the current
    activation. A copied branch operand moves no caller data. -/
namespace Makoto.S1.Raw.EchoBudget.Guards
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Budget} {a : Advice}
    {i n k h j : Nat} {t : Tokens} {s : Watch} {op : Op}
    {c : Config Window} {cs : List Advice}
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
open Raw.Full Raw.Full.Goal

variable {m u v : Mem} {d : Config Window} {r : Watch}
variable {kind : StmtKind}

def localOp : StmtKind → Bool
  | .Let .. | .Assign .. | .BoundsCheck .. | .While .. | .If .. => true
  | _ => false

theorem localStep (slot : p.fns[m.calls.live.fid]? = some f) (ok : localOp kind = true)
    (hit : HostLive.Machine.perform p m kind = .ok ⟨u,a,none⟩) :
    u.calls.live.fid = m.calls.live.fid ∧
      ∃ d, Calls.inside f m.calls.live.store kind = .ok d ∧ u.calls.live.store = d.data := by
  have rule : HostLive.Machine.perform p m kind = HostLive.Machine.ordinary m (do
      require ((Calls.touched kind).all fun l => !m.calls.live.views.contains l)
      let d ← Calls.inside f m.calls.live.store kind
      return ⟨{m.calls with live := {m.calls.live with store := d.data}},d.advice,d.result⟩) := by
    cases kind <;> first | contradiction |
      simp only [HostLive.Machine.perform,HostLive.Machine.marked,Bool.false_eq_true,if_false,
        Calls.perform,slot,must,bind,Except.bind]
  rw [rule] at hit
  simp only [require,bind,Except.bind] at hit
  split at hit <;> try contradiction
  cases done : Calls.inside f m.calls.live.store kind with
  | error err => rw [done] at hit;contradiction
  | ok d =>
    rw [done] at hit
    have data := congrArg (fun d => d.data) (Except.ok.inj hit)
    dsimp only at data
    subst u
    exact ⟨rfl,d,rfl,rfl⟩

theorem branchStep (hit : Continuous.eng.branch m (.Copy i) = .ok ⟨u,a,none⟩) :
    u.calls.live.fid = m.calls.live.fid ∧ u.calls.live.store = m.calls.live.store := by
  simp only [Continuous.eng,HostLive.Machine.engine,Calls.branch,Calls.moved,
    List.all_nil,require,ite_true,bind,Except.bind,Full.branch] at hit
  cases read : readOperand m.calls.live.store (.Copy i) with
  | none => rw [read] at hit;contradiction
  | some pair =>
    obtain ⟨value,store⟩ := pair
    have same : store = m.calls.live.store := by
      simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq,Prod.mk.injEq] at read
      obtain ⟨_,_,_,_,_,rfl⟩ := read
      rfl
    subst store
    rw [read] at hit
    simp only [must,pure,Except.pure] at hit
    split at hit <;> try contradiction
    rename_i ok
    split at ok <;> try contradiction
    rename_i pair
    cases pair
    cases ok
    have data := congrArg (fun d => d.data) (Except.ok.inj hit)
    dsimp only at data
    subst u
    exact ⟨rfl,rfl⟩

#print axioms localStep
#print axioms branchStep
end Makoto.S1.Raw.EchoBudget.Guards
