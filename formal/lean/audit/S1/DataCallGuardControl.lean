import DataCallGuardOrdinary

/-! Preserve a guard through assignment, switch dispatch, loop entry
    and arbitrary-depth jumps. Escaping the protected region recovers
    ordinary code. An early return uses the saved caller's own proof. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Program} {sites : List Site} {fid i j : Nat} {s : State}
    {f : Func} {d : Change} {b : Budget} {c : Config Window}

theorem redirect {k out : Spine Window} {leave : Bool} {depth : Nat}
    (path : Back p sites fid i j k) (ok : unwind leave depth k = .ok out) :
    Back p sites fid i j out := by
  induction path generalizing depth with
  | done stack => exact .done (jump stack ok)
  | join _ stack => exact .done (jump stack (by simpa only [unwind] using ok))
  | nested _ _ ih => exact ih (by simpa only [unwind] using ok)
  | @repeatLoop more l q first cycle path ih =>
    cases depth with
    | succ depth => exact ih (depth := depth) (by simpa only [unwind] using ok)
    | zero =>
      cases q <;> simp only [unwind,Except.ok.injEq] at ok
      case head => contradiction
      all_goals subst out; split <;> first | exact path | exact .repeatLoop cycle path

def localAction : StmtKind → Prop
  | .Call .. | .Return .. => False
  | _ => True

theorem unchangedSlots {a : StmtKind}
    (active : Distinct s.live.store i j) (ok : perform p s a = .ok d) (insideOnly : localAction a)
    (left : i ∉ touched a) (right : j ∉ touched a)
    : Distinct d.data.live.store i j := by
  simp only [perform,bindOk,mustOk,reqOk] at ok
  obtain ⟨_,_,_,_,ok⟩ := ok
  split at ok <;> try contradiction
  simp only [bindOk,pureOk] at ok
  obtain ⟨_,ran,rfl⟩ := ok
  obtain ⟨x,y,atX,atY,live⟩ := active
  exact ⟨x,y,(insideSame left ran).2.trans atX,(insideSame right ran).2.trans atY,live⟩

theorem controlStep {x : Stmt}
    (active : Distinct s.live.store i j)
    (back : Back p sites c.live.fid i j c.live.stack)
    (valid : transfers i j x.kind = true)
    (arms : ∀ arm ∈ children x.kind, Code p sites c.live.fid (.unequal i j true) arm)
    (ok : perform p s x.kind = .ok d) :
    let ev := act machine b c (plan p d.advice x)
    ev.status = .running → Saved p sites f b ev.state d.data c.saved →
      ev.state.saved.length = d.data.saved.length → InvAt p sites f b ev.state d.data := by
  obtain ⟨kind,site,span⟩ := x
  cases kind <;> try contradiction
  case Assign =>
    simp only [transfers,Bool.and_eq_true,decide_eq_true_eq] at valid
    have same := unchangedSlots active ok trivial valid.2.1 valid.2.2
    simp only [plan,atom]
    split
    · intro running; contradiction
    · exact fun _ held _ => ⟨resumedBlock same back,held⟩
  case Switch o choices =>
    simp only [transfers,Bool.and_eq_true,decide_eq_true_eq] at valid
    have same := unchangedSlots active ok trivial valid.2.1 valid.2.2
    simp only [plan]
    split
    · intro running; contradiction
    · split
      · rename_i arm found
        have code := arms arm.body (List.mem_map_of_mem (List.mem_of_getElem? found))
        exact fun _ held _ => ⟨⟨_,code,same,back⟩,held⟩
      · intro running; contradiction
  case While =>
    have same := unchangedSlots active ok trivial (by simp [touched]) (by simp [touched])
    simp only [children,List.forall_mem_cons] at arms
    exact fun _ held _ => ⟨.inr ⟨i,j,same,⟨valid,arms.1,arms.2.1⟩,back⟩,held⟩
  case Break | Continue =>
    have same := unchangedSlots active ok trivial (by simp [touched]) (by simp [touched])
    simp only [plan,act]
    split
    · exact fun _ held _ => ⟨resumedBlock same (redirect back (by assumption)),held⟩
    · intro running; contradiction
  case Return =>
    simp only [plan]
    split
    · intro running; contradiction
    · simp only [act]
      split
      · intro running; contradiction
      · rename_i caller more stack
        intro _ held height
        rw [stack] at held
        obtain ⟨now,rest⟩ := stackSaved.mp held
        exact ⟨resumed now height,rest⟩

#print axioms redirect
#print axioms unchangedSlots
#print axioms controlStep
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
