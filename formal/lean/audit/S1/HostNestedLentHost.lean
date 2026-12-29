import HostNestedLentOps
import HostLentState

/-! Transfer the write and the source obligations of the first host
    operation to an ordinary continuation inside a borrowed activation. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence.Nested
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable [Meaning] {p : Schema.Program} {f entry : Func} {root : Origin}
  {i n d site : Nat} {x : Window} {s : Store} {b : Raw.Budget} {sp : Schema.Span}
  {w : Effects.World} {obs : Machine.Obs} {slots : List Nat} {j : Nat} {xs : List Arg}
  {l : Lent.Loan} {code : Block} {I : Continue Window} {Q : Machine.Goal Window}

theorem lentHost (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (agree : HostQuestions.Fixed.Agrees p obs)
    (inv : Inv slots.contains root p b (pos (l.caller::l.saved) i x n []) (l.data i s))
    (rest : machine.rest x = ⟨.Call (some d) (.Fn j) xs [],site,sp⟩::code)
    (tag : Machine.marked p (.Call (some d) (.Fn j) xs []) = true)
    (away : f.params.length ≤ d)
    (prep : Calls.prepare p f l.args = some s)
    (left : Wrapper.Pending p f l.args (machine.rest x) s (fun _ => False))
    (fresh : spent machine b (pos (l.caller::l.saved) i x n []) = false) (rs : Machine.Tape obs)
    (resume : ∀ y out u, machine.rest y = code →
      Wrapper.Pending p f l.args code out (fun _ => False) →
      Goal.Complete p f out ∧ Goal.Spans p f l.args out →
      I (pos (l.caller::l.saved) i y (n+1) []) (l.data i out) u) :
    localGoal p b Q I (pos (l.caller::l.saved) i x n [])
      (effectAt machine (Machine.engine obs) p entry ⟨l.data i s,w,rs⟩ [.block x]) := by
  obtain ⟨next,found,after⟩ := unroll rest
  have shape : l.data i s =
      lent (l.up::l.outer) (some l.dst) l.space l.input i s l.views l.back := rfl
  rw [shape] at inv
  obtain ⟨g,a,pass⟩ := checkedLent selected inv found tag fresh w rs
  rw [← shape] at pass
  obtain ⟨slot,prepared,_⟩ := Machine.checked pass
  change p.fns[i]? = some g at slot
  rw [idx] at slot
  cases slot
  have same : a.dst = d := by
    obtain ⟨_,_,eq,_⟩ := Machine.called pass
    simp only [StmtKind.Call.injEq,Callee.Fn.injEq,Option.some.injEq] at eq
    exact eq.1.symm
  obtain ⟨out,u,done⟩ := Machine.admitted pass rs w
  have complete := (exactStep prepared).mp ⟨_,done⟩
  rw [rest] at left
  have model := hostTail left prepared (fun _ => agree) complete
  have ctrl : Raw.step machine p b {} (pos (l.caller::l.saved) i x n []) =
      ⟨.next,.running,pos (l.caller::l.saved) i next (n+1) []⟩ :=
    Machine.hostControl (stack := []) rfl found pass (time found fresh)
  rw [← shape] at inv
  have progress := advance (f := entry) (closedCalls selected) inv fresh w rs
  have ran : effectAt machine (Machine.engine obs) p entry ⟨l.data i s,w,rs⟩ [.block x] =
      .ok {data := ⟨Machine.put (l.data i s) out,u,Machine.tail rs⟩} := by
    simp only [effectAt,found,Machine.engine]
    exact Machine.host pass done
  simp only [show (pos (l.caller::l.saved) i x n []).live.stack = [.block x] from rfl,ran] at progress
  have typed := Goal.actTyped (S := l.data i out) progress.1 idx
  have kept := Lent.preserved prep (same.symm ▸ away) (HostLive.safe prepared done).store typed
  rw [ran]
  simp only [localGoal,ctrl]
  exact resume next out u after model kept

#print axioms lentHost
end Makoto.S1.HostLive.StaticFlow.Sequence.Nested
