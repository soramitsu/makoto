import LoanTraceProjection
import LoanControlVC

/-! The typed obligations remain unchanged. Lift the loop invariants
with safe histories and the frame property for local zero. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

variable {p : Schema.Program} {l : Structured.Layout} {s : State}
  {q : Structured.Goal} {q' : Control.Post State Value} {code : Structured.Code}

theorem transfer (link : Structured.Interface p) (ok : Structured.vc l code q s.frame)
    (before : Safe s.history)
    (post : ∀ e, ∀ t : State, q e t.frame → t.frame 0 = s.frame 0 → Safe t.history → q' e t) :
    Control.pre (both p) code q' s := by
  induction code generalizing s q q' with
  | skip => exact post _ _ ok rfl before
  | jump => exact post _ _ ok rfl before
  | stop j =>
    cases j with
    | none => exact post _ _ ok.2 rfl before
    | some j =>
      obtain ⟨a,get,_,_,last⟩ := ok
      exact ⟨.scalar a,get,post _ _ last rfl before⟩
  | run ops =>
    intro c
    obtain ⟨t,exec,goal,kept,valid⟩ := common (l := l) (q := q .normal) (ops := ops)
      link ok before c
    exact ⟨t,exec,post _ _ goal kept valid⟩
  | branch j yes no pos neg =>
    obtain ⟨cond,test,next⟩ := ok
    refine ⟨cond,by simp [both,model,Structured.model,test.2],?_⟩
    cases cond
    · exact neg (q := q) (by simpa using next) before post
    exact pos (q := q) (by simpa using next) before post
  | seq a b first rest =>
    refine first (q := Control.chain q (Structured.vc l b q))
      (q' := Control.chain q' (Control.pre (both p) b q')) ok before ?_
    intro e t done same good
    cases e with
    | normal => exact rest (q := q) done good (fun e u last kept => post e u last (kept.trans same))
    | ret | jump => exact post _ t done same good
  | loop h j a body =>
    obtain ⟨inv,⟨k,init⟩,rule⟩ := ok
    refine ⟨fun i t => inv i t.frame ∧ t.frame 0 = s.frame 0 ∧ Safe t.history,
      ⟨k,init,rfl,before⟩,?_⟩
    rintro i t ⟨live,old,valid⟩ c
    obtain ⟨u,exec,⟨cond,test,after⟩,eq,safe⟩ := common link (rule i t.frame live) valid c
    refine ⟨u,cond,exec,by simp [both,model,Structured.model,test.2],?_⟩
    have same := eq.trans old
    cases cond with
    | false => exact post _ u (by simpa using after) same safe
    | true =>
      simp only [if_true] at after ⊢
      apply body after safe
      intro e b done kept new
      have arg := kept.trans same
      cases e with
      | normal =>
        obtain ⟨k,lt,next⟩ := done
        exact ⟨k,lt,next,arg,new⟩
      | ret => exact post _ _ done arg new
      | jump leave depth =>
        cases depth with
        | succ => exact post _ _ done arg new
        | zero =>
          cases leave with
          | true => exact post _ _ done arg new
          | false =>
            obtain ⟨k,lt,next⟩ := done
            exact ⟨k,lt,next,arg,new⟩

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced
