import LoanFrameProject
import LoanOrderUniform

/-! A typed program has the same reachable ordinary stack states after
forgetting the history field. The two observers may choose entirely
different permitted permutations. Both satisfy the frame property at
each of those common states. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Footprint
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

variable {p : Schema.Program} {id limit : Nat} {init : Frame → Prop}
  {result : Option Value → Frame → Prop} {s : Frame} {code : Structured.Code}

def FrameLaw {S : Type} (m : Machine S) (read : S → Frame) (code : Structured.Code) (start : S) :=
  ∀ o z, Control.Path (Control.tick m o) (.enter code [] start 0) z → ∀ i,
    (untouched i code = true → read (state z) i = read start i) ∧
    (read (state z) i ≠ read start i →
      Change read i (Control.tick m o) (.enter code [] start 0) z)

theorem law {S : Type} {m : Machine S} {read : S → Frame}
    (ok : Respects m read) (code : Structured.Code) (start : S) :
    FrameLaw m read code start :=
  fun _ _ ran _ => ⟨fun free => stack ok free ran,changed ok ran⟩

def Aligned (p : Schema.Program) (code : Structured.Code) (s : Frame) :=
  ∀ a b z, Control.Path (Control.tick (Structured.machine p) a) (.enter code [] s 0) z ↔
    ∃ t, Control.Path (Control.tick (Traced.model p) b) (.enter code [] ⟨s,[]⟩ 0) t ∧
      project Traced.State.frame t = z

theorem simultaneous (link : Structured.Interface p)
    {l : Structured.Layout} (ok : Structured.vc l code (Structured.returns result) s)
    (o : Nat → Structured.Choice) (z : Stack Frame) :
    Control.Path (Control.tick (Structured.machine p) o) (.enter code [] s 0) z ↔
    ∃ t, Control.Path (Control.tick (Traced.model p) o) (.enter code [] ⟨s,[]⟩ 0) t ∧
      project Traced.State.frame t = z := by
  have pre := Traced.transfer (s := ⟨s,[]⟩)
    (q' := Traced.post (fun v t => result v t.frame ∧ Traced.Safe t.history))
    link ok (by simp [Traced.Safe])
    (by intro e t goal _ good; cases e <;> first | exact False.elim goal | exact ⟨goal,good⟩)
  obtain ⟨r,_,fuel,evalOk⟩ := Control.sound (o := o) (i := 0) pre
  have all := Control.simulation [] (evalOk fuel (Nat.le_refl _))
  have left : Traced.Projects (Traced.both p) (Traced.model p) _root_.id := Traced.monitored
  have right : Traced.Projects (Traced.both p) (Structured.machine p) Traced.State.frame := by
    rw [Structured.interface_model link]
    exact Traced.original
  constructor
  · intro seen
    obtain ⟨t,reached,eq⟩ := lift right all rfl seen
    have other := path left reached
    rw [self,self] at other
    exact ⟨t,other,eq⟩
  rintro ⟨t,reached,rfl⟩
  obtain ⟨u,seen,eq⟩ := lift left all rfl reached
  rw [self] at eq
  subst u
  exact path right seen

structure Safe (p : Schema.Program) (id limit : Nat) (s : Frame)
    (result : Option Value → Frame → Prop) : Prop where
  typed : ∃ v, ∃ t : Traced.State, ∃ i,
    result v t.frame ∧ Traced.Order.Uniform p id limit s v t i
  observed : ∃ code, Structured.decode p id limit = some code ∧ Aligned p code s ∧
    FrameLaw (Structured.machine p) _root_.id code s ∧
    FrameLaw (Traced.model p) Traced.State.frame code ⟨s,[]⟩

theorem checked (link : Structured.Interface p)
    (valid : Structured.Valid p id limit init result) (entry : init s) :
    Safe p id limit s result := by
  have all := Traced.Order.checked link valid entry
  refine ⟨all,?_⟩
  obtain ⟨_,_,_,_,uniform⟩ := all
  obtain ⟨l,c,_,decoded,vc⟩ := valid
  refine ⟨c,decoded,?_,law (structured link) _ _,law (recorded link) _ _⟩
  intro a b z
  rw [simultaneous link (vc s entry)]
  exact exists_congr (fun t => and_congr_left (fun _ => uniform.paths c decoded a b t))

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Footprint
