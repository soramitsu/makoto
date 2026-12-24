import OpenCoreProgram

namespace Makoto.S1.CoreVC.Native.OpenCore
open Bridge
open Machine (Config Label step Prefix Finishes Safe)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
/- Match S1 runs against finite observations of the unmonitored
machine. This result has no acceptance or well-formedness premise. -/

def Outcome (p : Schema.Program) (i : Nat) (d : Config) : Flow Result → Prop
  | .cut => True
  | .ret v => d.stack.isEmpty = true ∧ v = result p i d
  | .fault e => d.stack.isEmpty = false ∧ step p d = none ∧ e = failure
  | _ => False

def Observed (p : Schema.Program) (i : Nat) (c d : Config) (x : Flow Result) :=
  (∃ n, Prefix p c n d) ∧ Outcome p i d x

variable {p : Schema.Program} {i : Nat} {xs : List Int} {c d t : Config}
  {x : Flow Result} {g : Prop} {n : Nat} {l : Label}

theorem one (h : Makoto.S1.Run (translate p xs) (round p i) c d x g) :
    (back x = true ∧ ∃ l, step p c = some (l,d)) ∨
    (back x = false ∧ c = d ∧ Outcome p i d (unwind x)) := by
  cases h with
  | cut => exact .inr ⟨rfl,rfl,trivial⟩
  | yes empty branch =>
    cases branch with
    | cut => exact .inr ⟨rfl,rfl,trivial⟩
    | ret => exact .inr ⟨rfl,rfl,empty,rfl⟩
  | no work branch =>
    cases branch with
    | cut => exact .inr ⟨rfl,rfl,trivial⟩
    | act ran =>
      change delta p _ = .ok _ at ran
      unfold delta at ran
      split at ran
      · contradiction
      · rename_i label next edge
        cases ran
        exact .inl ⟨rfl,label,edge⟩
    | error ran =>
      change delta p _ = .error _ at ran
      unfold delta at ran
      split at ran
      · rename_i fail
        cases ran
        exact .inr ⟨rfl,rfl,work,fail,rfl⟩
      · contradiction

theorem prepend (first : step p c = some (l,d)) (later : Prefix p d n t) :
    Prefix p c (n+1) t := by
  induction later with
  | nil => exact .snoc .nil first
  | snoc _ edge ih => exact .snoc ih edge

theorem forward {cmd : Code Config Result} (h : Makoto.S1.Run (translate p xs) cmd c d x g)
    (eq : cmd = execute p i xs) : Observed p i c d x := by
  induction h <;> cases eq
  case cut => exact ⟨⟨0,.nil⟩,trivial⟩
  case repeatRound again first _ _ ih =>
    rcases one first with ⟨_,_,edge⟩ | ⟨stop,_⟩
    · obtain ⟨⟨_,path⟩,out⟩ := ih rfl
      exact ⟨⟨_,prepend edge path⟩,out⟩
    · rw [again] at stop
      contradiction
  case leave stop first _ =>
    rcases one first with ⟨again,_⟩|⟨_,rfl,out⟩
    · rw [again] at stop
      contradiction
    · exact ⟨⟨0,.nil⟩,out⟩

theorem extend (path : Prefix p c n d)
    (last : Makoto.S1.Run (translate p xs) (execute p i xs) d t x g) :
    ∃ g, Makoto.S1.Run (translate p xs) (execute p i xs) c t x g := by
  induction path generalizing g with
  | nil => exact ⟨_,last⟩
  | snoc _ edge ih =>
    apply ih
    refine Makoto.S1.Run.repeatRound (x := .next) (.no (enabled edge) (.act ?_)) rfl last
    change delta p _ = .ok _
    simp [delta,edge]

theorem observe (p : Schema.Program) (xs : List Int) (i : Nat) (c d : Config)
    (x : Flow Result) :
    (∃ g, Makoto.S1.Run (translate p xs) (execute p i xs) c d x g) ↔ Observed p i c d x := by
  constructor
  · rintro ⟨_,run⟩
    exact forward run rfl
  · rintro ⟨⟨_,path⟩,out⟩
    cases x with
    | cut => exact extend path .cut
    | ret v =>
      obtain ⟨empty,rfl⟩ := out
      exact extend path (.leave (x := .ret _) (.yes empty .ret) rfl)
    | fault e =>
      obtain ⟨work,none,rfl⟩ := out
      apply extend path
      refine Makoto.S1.Run.leave (x := .fault failure) (.no work (.error ?_)) rfl
      change delta p _ = .error _
      simp [delta,none]
    | next | brk | cont => contradiction

#print axioms one
#print axioms forward
#print axioms extend
#print axioms observe
end Makoto.S1.CoreVC.Native.OpenCore
