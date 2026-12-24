import LoanFrameProof

/-! The type-directed obligations exclude invalid destinations on
every reached primitive block. Check this dynamically on each path
so a bad destination in an unreachable arm does not spoil the result. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Footprint
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

def allowed (l : Structured.Layout) : Loop.Op → Bool
  | .copy j _ | .positive j _ | .increment j _ | .zero16 j =>
    decide (1 < j ∧ j < l.slots.length)
  | .dispatch => decide (1 < l.slots.length)
  | .step => decide (5 < l.slots.length)

def monitor (l : Structured.Layout) : Machine Frame where
  run c ops s := if ops.all (allowed l) then Loop.block merged c.val ops s else none
  test := (Structured.model merged).test
  result := (Structured.model merged).result

variable {p : Schema.Program} {l : Structured.Layout} {s : Frame} {q : Frame → Prop}
  {k : Loop.Op} {ops : List Loop.Op} {code : Structured.Code}

theorem destination {i : Nat} {a : Scalar} (ok : Structured.Write l i a) :
    1 < i ∧ i < l.slots.length := by
  obtain ⟨_,slot,_⟩ := ok.2
  exact ⟨ok.1,(List.getElem?_eq_some_iff.mp slot).choose⟩

theorem inside (ok : Structured.atom l k q s) : allowed l k = true := by
  cases k with
  | copy =>
    obtain ⟨_,_,_,write,_⟩ := ok
    exact decide_eq_true (destination write)
  | zero16 => exact decide_eq_true (destination ok.1)
  | positive =>
    obtain ⟨_,_,_,write,_⟩ := ok
    exact decide_eq_true (destination write)
  | increment =>
    obtain ⟨_,_,_,_,_,write,_⟩ := ok
    exact decide_eq_true (destination write)
  | dispatch =>
    obtain ⟨_,_,_,_,loan,_⟩ := ok
    exact decide_eq_true (List.getElem?_eq_some_iff.mp loan.1).choose
  | step =>
    obtain ⟨_,_,_,_,_,write,_⟩ := ok
    exact decide_eq_true (destination write).2

theorem legal (ok : Structured.actions l ops q s) : ops.all (allowed l) = true := by
  induction ops generalizing s with
  | nil => rfl
  | cons a rest ih =>
    have next : Structured.atom l a (Structured.actions l rest q) s := ok
    obtain ⟨_,_,tail,_⟩ := Structured.operation linked next (Traced.Order.plain 0)
    exact Bool.and_eq_true_iff.mpr ⟨inside next,ih tail⟩

theorem block (ok : Structured.actions l ops q s) (c : Structured.Choice) :
    ∃ t, (monitor l).run c ops s = some t ∧ q t := by
  obtain ⟨t,run,goal,_⟩ := Structured.straight linked ok c
  exact ⟨t,by simp only [monitor,legal ok,if_true,run],goal⟩

theorem weaken {S O C V : Type} {m : Control.Model S O C V} {a : Control.Tree O}
    {post stronger : Control.Post S V} {x : S}
    (ok : Control.pre m a stronger x) (imp : ∀ e s, stronger e s → post e s) :
    Control.pre m a post x := by
  induction a generalizing post stronger x with
  | skip | jump => exact imp _ _ ok
  | stop slot =>
    cases slot with
    | none => exact imp _ _ ok
    | some j =>
      obtain ⟨v,read,h⟩ := ok
      exact ⟨v,read,imp _ _ h⟩
  | run =>
    intro c
    obtain ⟨s,ran,done⟩ := ok c
    exact ⟨s,ran,imp _ _ done⟩
  | branch j a b yes no =>
    obtain ⟨flag,test,rest⟩ := ok
    refine ⟨flag,test,?_⟩
    cases flag
    · exact no (by simpa using rest) imp
    exact yes (by simpa using rest) imp
  | seq a b first rest =>
    refine first (stronger := Control.chain stronger (Control.pre m b stronger))
      (post := Control.chain post (Control.pre m b post)) ok ?_
    intro e s done
    cases e with
    | normal => exact rest done imp
    | ret | jump => exact imp _ _ done
  | loop h j a body =>
    obtain ⟨inv,entry,next⟩ := ok
    refine ⟨inv,entry,?_⟩
    intro k t live c
    obtain ⟨u,flag,exec,test,after⟩ := next k t live c
    refine ⟨u,flag,exec,test,?_⟩
    cases flag
    · exact imp _ _ (by simpa using after)
    simp only [if_true] at after ⊢
    apply body after
    intro e s good
    cases e with
    | normal => exact good
    | ret => exact imp _ _ good
    | jump b d =>
      cases d with
      | succ => exact imp _ _ good
      | zero => cases b; exact good; exact imp _ _ good

theorem accepted {post : Structured.Goal} (ok : Structured.vc l code post s) :
    Control.pre (monitor l) code post s := by
  induction code generalizing post s with
  | skip | jump => exact ok
  | stop j =>
    cases j with
    | none => exact ok.2
    | some j =>
      obtain ⟨a,read,_,_,goal⟩ := ok
      exact ⟨.scalar a,read,goal⟩
  | run ops => exact block (ops := ops) (l := l) (q := post .normal) ok
  | branch j _ _ yes no =>
    obtain ⟨b,flag,next⟩ := ok
    refine ⟨b,by simp [monitor,Structured.model,flag.2],?_⟩
    cases b
    · exact no (post := post) (by simpa using next)
    exact yes (post := post) (by simpa using next)
  | seq a b first rest =>
    have sub := first (post := Control.chain post (Structured.vc l b post)) ok
    exact weaken (post := Control.chain post (Control.pre (monitor l) b post)) sub (by
      intro e t done
      cases e with
      | normal => exact rest done
      | ret | jump => exact done)
  | loop ops j body ih =>
    obtain ⟨inv,entry,next⟩ := ok
    refine ⟨inv,entry,?_⟩
    intro k t live c
    obtain ⟨u,exec,flag,checked,after⟩ := block (next k t live) c
    refine ⟨u,flag,exec,by simp [monitor,Structured.model,checked.2],?_⟩
    cases flag
    · simpa using after
    simp only [if_true] at after ⊢
    exact ih after

theorem projects (link : Structured.Interface p) :
    Traced.Projects (monitor l) (Structured.machine p) id := by
  rw [Structured.interface_model link]
  refine ⟨?_,fun _ _ => rfl,fun _ _ => rfl⟩
  intro c ops s t run
  simp only [monitor] at run
  split at run
  · exact run
  contradiction

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Footprint
