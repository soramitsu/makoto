import LoanTraceCalls

/-! Typed primitive obligations imply agreement of entire blocks,
including their scalar state, held arguments and restored caller frames.
The proof-only model `both` keeps a successful transition precisely when
the two ordinary interpreters agree on its full output frame. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

variable {p : Schema.Program} {l : Structured.Layout} {s t : State} {q : Frame → Prop}
  {c : Structured.Choice} {k : Loop.Op} {ops : List Loop.Op}

theorem append {r : Record} (before : Safe s.history) (ok : Restored s.frame r) :
    Safe (save s r).history := by
  intro e mem
  rcases List.mem_cons.mp mem with eq | later
  · subst e; exact ⟨_,ok⟩
  exact before _ later

theorem atom (link : Structured.Interface p) (ok : Structured.atom l k q s.frame)
    (before : Safe s.history) (c : Structured.Choice) :
    ∃ t, perform p c.val s k = some t ∧
      Loop.applyOp merged c.val s.frame k = some t.frame ∧
      q t.frame ∧ t.frame 0 = s.frame 0 ∧ Safe t.history := by
  obtain ⟨out,ran,goal,kept⟩ := Structured.operation linked ok c
  cases k with
  | dispatch =>
    obtain ⟨x,y,u,v,loan,_⟩ := ok
    obtain ⟨r,good,_,_,run⟩ := exited link loan.2
    obtain ⟨new,old⟩ := run _ c.property
    cases Option.some.inj (ran.symm.trans old)
    exact ⟨save s r,by simp [perform,new],old,goal,kept,append before good⟩
  | step =>
    obtain ⟨j,input,_,lo,hi,_,x,y,u,v,loan,_⟩ := ok
    obtain ⟨r,good,_,_,run⟩ := stepped link loan.2 input ⟨lo,hi⟩
    obtain ⟨new,old⟩ := run _ c.property
    cases Option.some.inj (ran.symm.trans old)
    exact ⟨save s r,by simp [perform,new],old,goal,kept,append before good⟩
  | copy | zero16 | increment | positive =>
    refine ⟨⟨out,s.history⟩,?_,ran,goal,kept,before⟩
    simp only [Loop.applyOp] at ran
    simp only [perform,Loop.applyOp,ran,Option.map_some]

theorem straight (link : Structured.Interface p) (ok : Structured.actions l ops q s.frame)
    (before : Safe s.history) (c : Structured.Choice) :
    ∃ t, block p c.val ops s = some t ∧ Loop.block merged c.val ops s.frame = some t.frame ∧
      q t.frame ∧ t.frame 0 = s.frame 0 ∧ Safe t.history := by
  induction ops generalizing s with
  | nil => exact ⟨s,rfl,rfl,ok,rfl,before⟩
  | cons a ops ih =>
    obtain ⟨u,new,old,rest,kept,safe⟩ := atom (k := a) (l := l)
      (q := Structured.actions l ops q) link ok before c
    obtain ⟨v,new',old',post,last,good⟩ := ih rest safe
    refine ⟨v,?_,?_,post,last.trans kept,good⟩
    · simpa [block,List.foldlM,new] using new'
    simpa [Loop.block,List.foldlM,old] using old'

open scoped Classical in
noncomputable def both (p : Schema.Program) : Control.Model State (List Loop.Op) Structured.Choice Value :=
  {model p with run := fun c ops s => do
    let t ← block p c.val ops s
    if Loop.block merged c.val ops s.frame = some t.frame then some t else none}

theorem common (link : Structured.Interface p) (ok : Structured.actions l ops q s.frame)
    (before : Safe s.history) (c : Structured.Choice) :
    ∃ t, (both p).run c ops s = some t ∧ q t.frame ∧ t.frame 0 = s.frame 0 ∧ Safe t.history := by
  obtain ⟨t,new,old,post,kept,safe⟩ := straight link ok before c
  exact ⟨t,by simp [both,new,old],post,kept,safe⟩

theorem separate (good : (both p).run c ops s = some t) :
    (model p).run c ops s = some t ∧ (Structured.model merged).run c ops s.frame = some t.frame := by
  obtain ⟨u,new,last⟩ := Option.bind_eq_some_iff.mp good
  by_cases eq : Loop.block merged c.val ops s.frame = some u.frame
  · rw [if_pos eq] at last
    cases last
    exact ⟨new,eq⟩
  rw [if_neg eq] at last
  contradiction

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced
