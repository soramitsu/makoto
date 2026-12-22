import LoanTraceDerive

/-! Histories grow monotonically. Since every reachable configuration
can complete, the checked final history contains all completed calls
of that prefix, in order. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

def Extends (before after : List Record) := ∃ added, after = added ++ before

theorem unchanged (log : List Record) : Extends log log := ⟨[],rfl⟩
theorem extend {a b c : List Record} (first : Extends a b) (rest : Extends b c) : Extends a c := by
  obtain ⟨x,rfl⟩ := first
  obtain ⟨y,rfl⟩ := rest
  exact ⟨y ++ x,by rw [List.append_assoc]⟩

theorem earlier {a b : List Record} (h : Extends a b) (ok : Safe b) : Safe a := by
  obtain ⟨x,rfl⟩ := h
  exact fun r mem => ok r (List.mem_append.mpr (.inr mem))

variable {p : Schema.Program} {o : Sequence.Orders} {k : Loop.Op} {s t : State}
  {ops : List Loop.Op} {choose : Nat → Structured.Choice}

theorem after_op (h : perform p o s k = some t) : Extends s.history t.history := by
  cases k with
  | dispatch | step =>
    simp only [perform,Option.map_eq_some_iff] at h
    obtain ⟨r,_,rfl⟩ := h
    exact ⟨[r],rfl⟩
  | copy | positive | zero16 | increment =>
    simp only [perform,Option.map_eq_some_iff] at h
    obtain ⟨r,_,rfl⟩ := h
    exact unchanged _

theorem after_block (h : block p o ops s = some t) : Extends s.history t.history := by
  induction ops generalizing s with
  | nil => cases h; exact unchanged _
  | cons a rest ih =>
    obtain ⟨u,first,tail⟩ := Option.bind_eq_some_iff.mp h
    exact extend (after_op first) (ih tail)

abbrev Stack := Control.Config State (List Loop.Op) Value

def log : Stack → List Record
  | .enter _ _ s _ => s.history
  | .unwind r _ => r.state.history

theorem pop_keeps (r : Control.Done State Value) (top : Control.Cont (List Loop.Op)) (k) :
    log (Control.pop r top k) = r.state.history := by
  cases top with
  | block => cases h : r.label <;> simp [Control.pop,h,log]
  | restart =>
    cases h : r.label with
    | ret | normal => simp [Control.pop,h,log]
    | jump b d => cases b <;> cases d <;> simp [Control.pop,h,log,Control.proceed]

theorem after_tick {a b : Stack} (h : Control.tick (model p) choose a = some b) :
    Extends (log a) (log b) := by
  cases a with
  | unwind r stack =>
    cases stack with
    | nil => contradiction
    | cons top k =>
      cases h
      rw [pop_keeps]
      exact unchanged _
  | enter code stack s i =>
    cases code with
    | seq | skip | jump => cases h; exact unchanged _
    | stop j =>
      cases j with
      | none => cases h; exact unchanged _
      | some j =>
        cases r : (model p).result j s <;> simp [Control.tick,r] at h
        subst b; exact unchanged _
    | branch j yes no =>
      cases e : (model p).test j s <;> simp [Control.tick,e] at h
      subst b; exact unchanged _
    | run ops =>
      cases r : (model p).run (choose i) ops s <;> simp [Control.tick,r] at h
      subst b
      exact after_block (p := p) (o := (choose i).val) (ops := ops) r
    | loop ops j body =>
      cases r : (model p).run (choose i) ops s with
      | none => simp [Control.tick,r] at h
      | some t =>
        have growth := after_block (p := p) (o := (choose i).val) (ops := ops) (s := s) (t := t) r
        cases e : (model p).test j t with
        | none => simp [Control.tick,r,e] at h
        | some test =>
          cases test <;> simp [Control.tick,r,e] at h <;> subst b <;> exact growth

theorem after_path {a b : Stack} (h : Control.Path (Control.tick (model p) choose) a b) :
    Extends (log a) (log b) := by
  induction h with
  | done => exact unchanged _
  | next one _ ih => exact extend (after_tick one) ih

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced
