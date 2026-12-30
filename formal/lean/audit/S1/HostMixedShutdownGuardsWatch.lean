import HostMixedShutdownGuards

/-! Store one data sample per active loop, with suspended
    samples preserved across function calls. The observation
    state does not store ticks or count iterations. -/
namespace Makoto.S1.Raw.EchoBudget.Guards
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

inductive Zip {A B : Type} (R : A → B → Prop) : List A → List B → Prop where
  | nil : Zip R [] []
  | cons {x y xs ys} : R x y → Zip R xs ys → Zip R (x::xs) (y::ys)

theorem Zip.tail {A B : Type} {R : A → B → Prop} {xs : List A} {ys : List B}
    (h : Zip R xs ys) : Zip R xs.tail ys.tail := by
  cases h with
  | nil => exact .nil
  | cons _ next => exact next

structure Watch where
  here : List Previous := []
  callers : List (List Previous) := []

abbrev Rows := Zip (fun (r : Previous) (n : Nat) => r.remaining ≤ n)

structure Bound (s : Watch) (t : Tokens) : Prop where
  loops : Rows s.here t.here
  stack : Zip Rows s.callers t.callers

def Watch.change (s : Watch) (i : Nat) : Op → Watch
  | .loop l => {s with here := .fresh i l.site :: s.here}
  | .call .. => ⟨[],s.here :: s.callers⟩
  | .ret => ⟨s.callers.headD [],s.callers.tail⟩
  | .jump 0 true => {s with here := s.here.tail}
  | _ => s

def Watch.pop (s : Watch) := {s with here := s.here.tail}
def Watch.take (s : Watch) (x : Sample) := {s with here := .seen x :: s.here.tail}

variable {p : Schema.Program} {f : Func} {b : Budget} {a : Advice}
    {i n k h j : Nat} {t : Tokens} {s : Watch} {op : Op}
    {c : Config Window} {cs : List Advice}
theorem initial : Bound {} {} := ⟨.nil,.nil⟩

theorem Bound.change (h : Bound s t) (i : Nat) (op : Op) :
    Bound (s.change i op) (t.change i op) := by
  unfold Watch.change Tokens.change
  split
  · exact ⟨.cons (Nat.le_refl _) h.loops,h.stack⟩
  · exact ⟨.nil,.cons h.loops h.stack⟩
  · obtain ⟨_,xs⟩ := s
    obtain ⟨_,ys⟩ := t
    have paired : Zip Rows xs ys := h.stack
    cases paired with
    | nil => exact ⟨.nil,.nil⟩
    | cons first next => exact ⟨first,next⟩
  · exact ⟨h.loops.tail,h.stack⟩
  split <;> first | exact h | contradiction | exact False.elim (by solve_by_elim)

theorem Bound.pop (h : Bound s t) :
    Bound s.pop (t.drop false) := ⟨h.loops.tail,h.stack⟩

theorem Bound.take (h : Bound s t) {x : Sample} {last : Previous} {rest : List Previous}
    (top : s.here = last::rest) (progress : last.next x = true) (yes : x.take = true) :
    0 < t.here.headD 0 ∧ Bound (s.take x) (t.drop true) := by
  obtain ⟨ns,more⟩ := t
  have paired : Rows (last::rest) ns := top ▸ h.loops
  cases paired with
  | cons first next =>
    have le := Previous.allowed first progress yes
    refine ⟨le.1,?_,h.stack⟩
    simp only [Watch.take,top,List.tail_cons,Tokens.drop,if_true,List.headD_cons]
    exact .cons le.2 next

#print axioms Zip.tail
#print axioms initial
#print axioms Bound.change
#print axioms Bound.pop
#print axioms Bound.take
end Makoto.S1.Raw.EchoBudget.Guards
