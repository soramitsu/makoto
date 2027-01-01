import WindowsWorkerIntent
import WindowsWorkerCheck

/-! Tie an offered registry trace to one particular worker return.
    The caller does not provide a proof that the effect or recipient
    is right. The simulated list transitions decide this. -/
namespace Makoto.S1.Cooperative.Lifecycle.Windows.Links
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {V : Type} [DecidableEq V]

def attempts (v : V) : List (Event V × Effect V) → Bool
  | [(.reserve _,_),(.finish w,_),(.collect _,_)]
  | [(.finish w,_),(.reserve _,_),(.collect _,_)] => decide (w = v)
  | _ => false

theorem attempted {es : List (Event V × Effect V)} {v : V} :
    attempts v es ↔ JoinIntent v es := by
  constructor
  · unfold attempts
    split
    · rename_i i a w b h c
      simp only [decide_eq_true_eq]
      rintro rfl
      exact ⟨_,_,_,_,_,.inl rfl⟩
    · rename_i w a i b h c
      simp only [decide_eq_true_eq]
      rintro rfl
      exact ⟨_,_,_,_,_,.inr rfl⟩
    · simp
  · rintro ⟨i,h,a,b,c,rfl | rfl⟩ <;> simp [attempts]

def checkJoin (s : State V) (j : Nat) (v : V) (xs : List (Change V)) : Option (State V) :=
  if s.last + 1 < 2^64 ∧ s.last + 1 ≠ j ∧ attempts v (xs.flatMap (actions (s.last+1))) then
    check (link s j) xs
  else none

variable {s t : State V} {j : Nat} {v : V} {xs : List (Change V)}

theorem checkedJoin (ok : Valid s) :
    checkJoin s j v xs = some t ↔
      s.last + 1 < 2^64 ∧ s.last + 1 ≠ j ∧
      JoinOrder j v (xs.flatMap (actions (s.last+1))) ∧
      Trace (rollback s j) (xs.flatMap (apart (s.last+1))) t := by
  simp [checkJoin,checked,attempted]
  constructor
  · rintro ⟨⟨room,other,intent⟩,run⟩
    exact ⟨room,other,(interleavedJoin ok room other intent).mp run⟩
  · rintro ⟨room,other,order,back⟩
    have intent : JoinIntent v (xs.flatMap (actions (s.last+1))) :=
      ⟨j,j,.keep,.keep,.copy j v,order⟩
    exact ⟨⟨room,other,intent⟩,(interleavedJoin ok room other intent).mpr ⟨order,back⟩⟩

theorem finalCopy (ok : Valid s) (accepted : checkJoin s j v xs = some t) :
    Trace s (.spawn j :: xs) t ∧ Valid t ∧ find (s.last+1) t.rows = none ∧
    ∀ tail z, Trace t tail z → find (s.last+1) z.rows = none ∧
      tail.flatMap (actions (s.last+1)) = [] := by
  obtain ⟨room,other,order,back⟩ := (checkedJoin ok).mp accepted
  have intent : JoinIntent v (xs.flatMap (actions (s.last+1))) :=
    ⟨j,j,.keep,.keep,.copy j v,order⟩
  have full := (interleavedJoin ok room other intent).mpr ⟨order,back⟩
  obtain ⟨ht,path⟩ := projects (commit ok (.rollback j room)).1 back
  rw [undone] at path
  have old : s.last+1 < (view (V := V) ⟨s.last+1,s.rows⟩).next := Nat.lt_succ_self _
  have gone := (absent old (fresh ok.2.2 (Nat.le_refl _)) path).1
  exact ⟨.cons (.launch j room) full,ht,gone,fun _ _ tail =>
    absent (projectWorker old path).1 gone (projects ht tail).2⟩

#print axioms attempted
#print axioms checkedJoin
#print axioms finalCopy
end Makoto.S1.Cooperative.Lifecycle.Windows.Links
