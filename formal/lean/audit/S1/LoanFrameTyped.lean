import LoanFrameLayout

/-! Every actually reached write targets a declared slot other than
the input. The result applies even with dead out-of-bounds writes
elsewhere in the syntax. Slot one changes only through calls. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Footprint
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

variable {p : Schema.Program} {l : Structured.Layout} {s : Frame}
  {code : Structured.Code} {result : Option Value → Frame → Prop}
  {i : Nat} {a : Loop.Op} {o : Nat → Structured.Choice}

theorem active {x y : Stack Frame} (edge : Control.tick (monitor l) o x = some y) :
    (executing x).all (allowed l) = true := by
  cases x with
  | unwind => rfl
  | enter c stack t k =>
    cases c with
    | run ops | loop ops _ _ =>
      cases ok : ops.all (allowed l) with
      | false => simp only [Control.tick,monitor,ok,Bool.false_eq_true,if_false,Option.map_none,
          bind,Option.bind_none] at edge; contradiction
      | true => exact ok
    | skip | seq | branch | jump | stop => rfl

theorem reached {q : Structured.Goal} (link : Structured.Interface p)
    (ok : Structured.vc l code q s)
    {z : Stack Frame}
    (ran : Control.Path (Control.tick (Structured.machine p) o) (.enter code [] s 0) z) :
    (executing z).all (allowed l) = true := by
  obtain ⟨r,_,fuel,evalOk⟩ := Control.sound (o := o) (i := 0) (accepted ok)
  have completed := Control.simulation [] (evalOk fuel (Nat.le_refl _))
  obtain ⟨x,path,eq⟩ := lift (projects link) completed rfl ran
  rw [self] at eq
  subst z
  cases completed.resume rfl path with
  | done => rfl
  | next edge _ => exact active edge

theorem in_range (legal : allowed l a = true) (hit : writes i a = true) :
    0 < i ∧ i < l.slots.length ∧ (i = 1 → a = .step ∨ a = .dispatch) := by
  cases a with
  | copy | positive | increment | zero16 =>
    simp [writes] at hit
    subst i
    simp [allowed] at legal
    refine ⟨by omega,legal.2,fun eq => ?_⟩
    omega
  | dispatch =>
    simp [allowed] at legal
    simp [writes] at hit
    exact ⟨by omega,by omega,fun _ => .inr rfl⟩
  | step =>
    simp [allowed] at legal
    simp [writes] at hit
    exact ⟨by omega,by omega,fun _ => .inl rfl⟩

def Bounded {S : Type} (m : Machine S) (read : S → Frame)
    (l : Structured.Layout) (code : Structured.Code) (s : S) :=
  ∀ o z, Control.Path (Control.tick m o) (.enter code [] s 0) z →
    (∀ k ∈ executing z, ∀ i, writes i k = true →
      0 < i ∧ i < l.slots.length ∧ (i = 1 → k = .step ∨ k = .dispatch)) ∧
    ∀ i, i = 0 ∨ l.slots.length ≤ i → read (state z) i = read s i

theorem bounded {S : Type} {m : Machine S} {read : S → Frame} {start : S}
    (law : Respects m read)
    (covered : ∀ o z, Control.Path (Control.tick m o) (.enter code [] start 0) z →
      (executing z).all (allowed l) = true) :
    Bounded m read l code start := by
  intro order z path
  refine ⟨fun k mem i hit => in_range (List.all_eq_true.mp (covered order z path) k mem) hit,?_⟩
  intro j outside
  apply unwritten law path
  intro b _ before _ _ op mem
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨lo,hi,_⟩ := in_range (List.all_eq_true.mp (covered order b before) op mem) yes
  omega

theorem project_ops {S T : Type} (read : S → T) (z : Stack S) :
    executing (project read z) = executing z := by
  cases z with
  | unwind => rfl
  | enter c => cases c <;> rfl

def Guarded (p : Schema.Program) (id limit : Nat) (s : Frame)
    (result : Option Value → Frame → Prop) :=
  Safe p id limit s result ∧
  ∃ l code, Structured.layout p id = some l ∧ Structured.decode p id limit = some code ∧
    Bounded (Structured.machine p) _root_.id l code s ∧
    Bounded (Traced.model p) Traced.State.frame l code ⟨s,[]⟩

theorem well_scoped {id limit : Nat} {init : Frame → Prop}
    (link : Structured.Interface p) (valid : Structured.Valid p id limit init result)
    (entry : init s) : Guarded p id limit s result := by
  have safe := checked link valid entry
  obtain ⟨l,c,layout,parsed,all⟩ := valid
  have verified := all _ entry
  refine ⟨safe,l,c,layout,parsed,bounded (structured link) (fun _ _ path =>
    reached link verified path),bounded (recorded link) ?_⟩
  intro order z path
  have plain := (simultaneous link verified order (project Traced.State.frame z)).mpr ⟨_,path,rfl⟩
  rw [← project_ops Traced.State.frame z]
  exact reached link verified plain

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Footprint
