import LoanInnerRows

/-! The released dispatcher makes two distinct calls to fan with a
whole-root loan. Prove the slot pattern for every array and every
permitted order of writeback, including calls after the relay's edit. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Inner
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 16000000

theorem covered : Sequence.Covers (atIndex 1) :=
  Sequence.accepts_iff.mp ((Sequence.Demo.equivalent 1).1.mp
    Sequence.Certificates.Link.Combined.closed)

abbrev View := Nat × Nat × Nat × Nat × Bool × Bool × Bool

/-- Caller, site, callee, loan count, whole-root loan, vacant root in
the suspended caller and restored root in the resumed caller. -/
def view (e : Event) : View :=
  (e.caller,e.site,e.plan.id,e.plan.loans.length,Vacancy.hidden e.plan.loans 0,
    (e.held 0).isNone,(e.resumed 0).isSome)

def pattern : List View :=
  [(8,2,7,2,false,false,true),
   (7,0,6,1,true,true,true),
   (6,3,5,4,false,false,true),
   (7,6,6,1,true,true,true),
   (6,3,5,4,false,false,true)]

theorem layout (x y u v : Row) :
    (simulate (atIndex 1) Sequence.plain 4 8 (Example.outerInput x y u v)).map
      (fun t => t.2.map view) = some pattern := by rfl

theorem dispatch (x y u v : Row) :
    ∃ t es, SafeTrace (atIndex 1) es ∧ es.map view = pattern ∧
      es.map slots = expectedSlots x y u v ∧
      t 0 = some (Combined.written x y u v) ∧
      ∀ o, Sequence.Allowed o →
        simulate (atIndex 1) o 4 8 (Example.outerInput x y u v) = some (t,es) := by
  obtain ⟨t,es,final,safe,exec⟩ := success (i := 8) (depth := 4) covered
    rfl (Sequence.Demo.initiated 1 x y u v) (by decide)
  have seen := layout x y u v
  have data := contents x y u v
  rw [exec _ Sequence.ordinary] at seen data
  obtain ⟨_,expected,got,_,_⟩ := Sequence.Demo.output x y u v
  cases final.unique rfl expected
  exact ⟨t,es,safe,Option.some.inj seen,Option.some.inj data,got,exec⟩

def expected : Machine.Label → List View
  | .pop _ => pattern
  | _ => []

def Updated (l : Machine.Label) (m : Memory) (es : List Event) : Prop :=
  match l with
  | .pop _ => ∃ x y u v, m.current.frame = Example.outerInput x y u v ∧
      es.map slots = expectedSlots x y u v
  | _ => es = []

private theorem shape {l : Machine.Label} {m u v : Memory} {es : List Event}
    (h : Effect (atIndex 1) Dispatch.route l m u)
    (got : perform (atIndex 1) Dispatch.route plain (Vacancy.shadow m) l = some (v,es)) :
    es.map view = expected l ∧ Updated l m es := by
  cases h with
  | silent => cases got; exact ⟨rfl,rfl⟩
  | push =>
    simp only [perform,bind,Option.bind_eq_some_iff] at got
    obtain ⟨_,_,tail⟩ := got
    cases tail
    exact ⟨rfl,rfl⟩
  | @pop e i s q f g stack a out t chosen _ target _ _ start _ _ _ _ =>
    subst q
    change some Dispatch.borrower = some g at target
    cases target
    obtain ⟨x,y,b,c,rfl⟩ := Example.dispatchInputs
      (Sequence.Demo.reheader (d := (atIndex 1).toWorld) start rfl)
    obtain ⟨reply,events,_,seen,data,_,ran⟩ := dispatch x y b c
    have plainStep := ran _ Sequence.ordinary
    have depth : (atIndex 1).rank 8 + 1 = 4 := rfl
    simp [perform,Vacancy.shadow,Vacancy.held,guard,Dispatch.route,plain,depth] at got
    rw [plainStep] at got
    simp only [Option.bind_some,Option.bind_eq_some_iff] at got
    obtain ⟨_,_,tail⟩ := got
    cases tail
    exact ⟨seen,x,y,b,c,rfl,data⟩

theorem step_layout {l : Machine.Label} {c b : Config}
    (h : Edge prog (atIndex 1) Dispatch.route c l b) :
    ∃ es, SafeTrace (atIndex 1) es ∧ es.map view = expected l ∧
      Updated l c.memory es ∧ ∀ o, Allowed o → next prog (atIndex 1) Dispatch.route o (Vacancy.physical c) =
        some (l,Vacancy.physical b,es) := by
  obtain ⟨es,good,ran⟩ := edge covered h
  have got := ran _ ordinary
  simp only [next,Vacancy.physical,h.scalar,bind,Option.bind_some] at got
  obtain ⟨⟨m,events⟩,done,tail⟩ := Option.bind_eq_some_iff.mp got
  cases tail
  obtain ⟨layout,data⟩ := shape h.memory done
  exact ⟨_,good,layout,data,ran⟩

end Makoto.S1.Loans.Nested.Borrow.Joint.Inner
