import LoanFrameSyntax

/-! Project arbitrary prefixes of successful runs. The converse uses
determinism and a successful path of the stronger machine. It requires
no replay hypothesis about unverified blocks. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Footprint
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

variable {S T : Type} {m : Machine S} {n : Machine T} {view : S → T}
  {o : Nat → Structured.Choice} {x y : Stack S} {z : Stack T}

def project (view : S → T) : Stack S → Stack T
  | .enter a k s i => .enter a k (view s) i
  | .unwind r k => .unwind (Traced.observe view r) k

theorem self (x : Stack S) : project id x = x := by
  cases x <;> rfl

theorem project_pop (view : S → T) (r : Control.Done S Value)
    (top : Control.Cont (List Loop.Op)) (k) :
    project view (Control.pop r top k) = Control.pop (Traced.observe view r) top k := by
  cases top with
  | block b => cases h : r.label <;> simp [project,Control.pop,h,Traced.observe]
  | restart h j b =>
    cases e : r.label with
    | normal | ret => simp [project,Control.pop,e,Traced.observe]
    | jump leave d =>
      cases leave <;> cases d <;> simp [project,Control.pop,e,Traced.observe,Control.proceed]

theorem tick (law : Traced.Projects m n view) (ran : Control.tick m o x = some y) :
    Control.tick n o (project view x) = some (project view y) := by
  cases x with
  | unwind r frames =>
    cases frames with
    | nil => contradiction
    | cons top k =>
      cases ran
      rw [project_pop]
      rfl
  | enter code stack s i =>
    cases code with
    | skip | seq | jump => cases ran; rfl
    | stop slot =>
      cases slot with
      | none => cases ran; rfl
      | some j =>
        cases test : m.result j s <;> simp [Control.tick,test] at ran
        subst y
        simp [Control.tick,project,law.result,test,Traced.observe]
    | run ops =>
      cases step : m.run (o i) ops s <;> simp [Control.tick,step] at ran
      subst y
      simp [project,Control.tick,law.op _ _ _ _ step,Traced.observe,Control.proceed]
    | branch j a b =>
      cases test : m.test j s <;> simp [Control.tick,test] at ran
      subst y
      simp [project,Control.tick,law.test,test]
    | loop ops j body =>
      cases step : m.run (o i) ops s with
      | none => simp [Control.tick,step] at ran
      | some t =>
        cases test : m.test j t with
        | none => simp [Control.tick,step,test] at ran
        | some b =>
          cases b <;> simp [Control.tick,step,test] at ran <;> subst y <;>
            simp [project,Control.tick,law.op _ _ _ _ step,law.test,test,Control.proceed,Traced.observe]

theorem path (law : Traced.Projects m n view) (ran : Control.Path (Control.tick m o) x y) :
    Control.Path (Control.tick n o) (project view x) (project view y) := by
  induction ran with
  | done => exact .done _
  | next step _ ih => exact .next (tick law step) ih

theorem lift (law : Traced.Projects m n view) (complete : Control.Path (Control.tick m o) x y)
    (halt : Control.tick n o (project view y) = none)
    (observed : Control.Path (Control.tick n o) (project view x) z) :
    ∃ t, Control.Path (Control.tick m o) x t ∧ project view t = z := by
  induction complete with
  | done =>
    cases observed with
    | done => exact ⟨_,.done _,rfl⟩
    | next first _ => rw [halt] at first; contradiction
  | next step rest ih =>
    cases observed with
    | done => exact ⟨_,.done _,rfl⟩
    | next first more =>
      rw [tick law step] at first
      cases first
      obtain ⟨t,run,eq⟩ := ih halt more
      exact ⟨t,.next step run,eq⟩

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Footprint
