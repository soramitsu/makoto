import LoanFrameCalls

/-! Dynamic attribution. A changed local requires an actually executed
block with a matching destination, between the chosen endpoints.
A write in a skipped branch or a pending continuation is insufficient. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Footprint
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

abbrev Machine (S : Type) := Control.Model S (List Loop.Op) Structured.Choice Value
abbrev Stack (S : Type) := Control.Config S (List Loop.Op) Value

variable {S : Type} {read : S → Frame} {m : Machine S}
  {p : Schema.Program} {o : Nat → Structured.Choice} {x y z : Stack S}
  {s t : S} {ops : List Loop.Op} {i : Nat}

def Respects (m : Machine S) (read : S → Frame) :=
  ∀ c ops s t, m.run c ops s = some t → ∀ i, Clear i ops → read t i = read s i

theorem sequence (step : S → Loop.Op → Option S)
    (law : ∀ s t k, step s k = some t → ∀ i, writes i k = false → read t i = read s i)
    (ok : ops.foldlM step s = some t) (free : Clear i ops) : read t i = read s i := by
  induction ops generalizing s with
  | nil => cases ok; rfl
  | cons k rest ih =>
    obtain ⟨u,first,tail⟩ := Option.bind_eq_some_iff.mp ok
    exact (ih tail (fun b hb => free b (List.mem_cons_of_mem _ hb))).trans
      (law _ _ _ first _ (free _ List.mem_cons_self))

theorem structured (link : Structured.Interface p) : Respects (Structured.machine p) id :=
  fun c _ _ _ ok _ free =>
    sequence (read := id) (Structured.invoke p c.val)
      (fun _ _ _ ran _ clear => ordinary link clear ran) ok free

theorem recorded (link : Structured.Interface p) : Respects (Traced.model p) Traced.State.frame :=
  fun c _ _ _ ok _ free =>
    sequence (read := Traced.State.frame) (Traced.perform p c.val)
      (fun _ _ _ ran _ clear => traced link clear ran) ok free

def state : Stack S → S
  | .enter _ _ s _ => s
  | .unwind answer _ => answer.state

def executing : Stack S → List Loop.Op
  | .enter (.run ops) _ _ _ | .enter (.loop ops _ _) _ _ _ => ops
  | _ => []

theorem unwinding (r : Control.Done S Value) (top : Control.Cont (List Loop.Op)) (k) :
    state (Control.pop r top k) = r.state := by
  cases top with
  | block => cases h : r.label <;> simp [Control.pop,h,state]
  | restart =>
    cases h : r.label with
    | ret | normal => simp [Control.pop,h,state]
    | jump b d => cases b <;> cases d <;> simp [Control.pop,h,state,Control.proceed]

theorem transition (law : Respects m read)
    (step : Control.tick m o x = some y) (clear : Clear i (executing x)) :
    read (state y) i = read (state x) i := by
  cases x with
  | unwind r stack =>
    cases stack with
    | nil => contradiction
    | cons top rest =>
      cases step
      rw [unwinding]
      rfl
  | enter code stack s j =>
    cases code with
    | skip | jump | seq => cases step; rfl
    | stop slot =>
      cases slot with
      | none => cases step; rfl
      | some index =>
        cases h : m.result index s <;> simp [Control.tick,h] at step
        subst y; rfl
    | run ops =>
      cases h : m.run (o j) ops s <;> simp [Control.tick,h] at step
      subst y
      exact law _ _ _ _ h _ clear
    | branch index _ _ =>
      cases h : m.test index s <;> simp [Control.tick,h] at step
      subst y; rfl
    | loop ops index body =>
      cases h : m.run (o j) ops s with
      | none => simp [Control.tick,h] at step
      | some t =>
        cases test : m.test index t with
        | none => simp [Control.tick,h,test] at step
        | some b =>
          cases b <;> simp [Control.tick,h,test] at step <;> subst y <;> exact law _ _ _ _ h _ clear

def Change (read : S → Frame) (i : Nat) (next : Stack S → Option (Stack S)) (x y : Stack S) :=
  ∃ a b k, Control.Path next x a ∧ next a = some b ∧ Control.Path next b y ∧
    k ∈ executing a ∧ writes i k = true ∧ read (state b) i ≠ read (state a) i

theorem changed (law : Respects m read) (ran : Control.Path (Control.tick m o) x y)
    (different : read (state y) i ≠ read (state x) i) :
    Change read i (Control.tick m o) x y := by
  induction ran with
  | done => contradiction
  | @next a b c one rest ih =>
    by_cases same : read (state b) i = read (state a) i
    · obtain ⟨u,v,k,early,next,late,mem,yes,actual⟩ := ih (fun eq => different (eq.trans same))
      exact ⟨u,v,k,.next one early,next,late,mem,yes,actual⟩
    have existsWrite : ∃ k ∈ executing a, writes i k = true := by
      apply Classical.byContradiction
      intro no
      exact same (transition law one (fun k mem =>
        Bool.eq_false_iff.mpr (fun h => no ⟨k,mem,h⟩)))
    obtain ⟨k,mem,yes⟩ := existsWrite
    exact ⟨a,b,k,.done _,one,rest,mem,yes,same⟩

theorem unwritten (law : Respects m read) (ran : Control.Path (Control.tick m o) x y)
    (absent : ∀ a b, Control.Path (Control.tick m o) x a → Control.tick m o a = some b →
      Control.Path (Control.tick m o) b y → Clear i (executing a)) :
    read (state y) i = read (state x) i := by
  apply Classical.byContradiction
  intro diff
  obtain ⟨a,b,k,first,next,tail,mem,yes,_⟩ := changed law ran diff
  have off := absent _ _ first next tail _ mem
  rw [off] at yes
  contradiction

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Footprint
