import TopCorrected

/-! Bounds on internal wrapper calls. External handlers may expose their
own limits but calls across these fourteen bodies need only seven levels. -/
namespace NiuePay.TopControl
set_option autoImplicit false
set_option maxHeartbeats 4000000

def rank : Proc → Nat
  | .step => 6
  | .top => 5
  | .instruction => 4
  | .decode => 3
  | .attempt => 2
  | .a64 | .t32 => 1
  | _ => 0

def earlier (n : Nat) : Op → Bool
  | .outer _ => true
  | .inner callee => decide (rank callee < n)

def below (n : Nat) : Tree → Bool
  | .ret _ _ | .propagate | .stop => true
  | .outside why => decide (why ≠ .depth)
  | .reset t | .write _ _ t | .advance _ t | .unmatched t | .discard t => below n t
  | .test _ y z => below n y && below n z
  | .call op _ y z => earlier n op && (below n y && below n z)

def Ranked (p : Program) : Prop := ∀ proc, below (rank proc) (p proc) = true

theorem source_ranked : Ranked sail := by intro proc; cases proc <;> rfl
theorem generated_ranked : Ranked generated := by intro proc; cases proc <;> rfl
theorem guarded_ranked : Ranked (checked sail) := by intro proc; cases proc <;> rfl
theorem corrected_ranked : Ranked corrected := by intro proc; cases proc <;> rfl

variable {α : Type}

/-- The wrapper layer cannot create an internal depth boundary. -/
def Finished : Outcome α → Prop
  | .outside why => why ≠ .depth
  | _ => True

def Equivalent (a b : Outcome α) : Prop := a = b ∧ Finished a

theorem eval_smaller (n : Nat) (a b : Invoke α)
    (h : ∀ op, earlier n op = true → ∀ args w, Equivalent (a op args w) (b op args w))
    (t : Tree) (f : Frame α) (small : below n t = true) :
    Equivalent (eval a t f) (eval b t f) := by
  induction t generalizing f with
  | ret | propagate | stop | discard => simp [eval, Equivalent, Finished]
  | outside reason =>
    have ok : reason ≠ .depth := of_decide_eq_true small
    exact ⟨rfl,ok⟩
  | reset _ ih | write _ _ _ ih | advance _ _ ih | unmatched _ ih =>
    simp only [eval]
    exact ih _ small
  | test _ _ _ ih jh =>
    simp only [below,Bool.and_eq_true] at small
    simp only [eval]
    split
    · exact jh _ small.2
    · exact ih _ small.1
  | call op args _ _ ih jh =>
    simp only [below,Bool.and_eq_true] at small
    obtain ⟨same,done⟩ := h op small.1 (args.map (val f)) f.world
    simp only [eval,←same]
    cases e : a op (args.map (val f)) f.world with
    | ok => exact ih _ small.2.1
    | thrown => exact jh _ small.2.2
    | stop => exact ⟨rfl,trivial⟩
    | outside => rw [e] at done; exact ⟨rfl,done⟩


def Terminating (ext : Handler α) : Prop :=
  ∀ op args w, Finished (ext op args w)

theorem stabilize (p : Program) (ranked : Ranked p) (ext : Handler α) (finite : Terminating ext)
    (fuel other : Nat) (proc : Proc) (args : List Nat) (w : World α)
    (h : rank proc < fuel) (h' : rank proc < other) :
    Equivalent (run p ext fuel proc args w) (run p ext other proc args w) := by
  induction fuel generalizing other proc args w with
  | zero => exact False.elim ((Nat.not_lt_zero _) h)
  | succ fuel ih =>
    cases other with
    | zero => exact False.elim ((Nat.not_lt_zero _) h')
    | succ m =>
      simp only [run]
      apply eval_smaller (rank proc) _ _ _ _ _ (ranked proc)
      intro op prior xs v
      cases op with
      | outer name => exact ⟨rfl,finite name xs v⟩
      | inner next =>
        have lt : rank next < rank proc := of_decide_eq_true prior
        exact ih m next xs v (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ h))
          (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ h'))

theorem seven (p : Program) (ranked : Ranked p) (ext : Handler α) (finite : Terminating ext)
    (extra : Nat) (proc : Proc) (args : List Nat) (w : World α) :
    Equivalent (run p ext 7 proc args w) (run p ext (7+extra) proc args w) := by
  have lt : rank proc < 7 := by cases proc <;> decide
  exact stabilize p ranked ext finite _ _ _ _ _ lt (Nat.lt_of_lt_of_le lt (Nat.le_add_right _ _))

theorem corrected_step (ext : Handler α) (finite : Terminating ext)
    (w : World α) (extra : Nat) :
    Equivalent (run corrected ext 7 .step [] w) (run sail ext (7+extra) .step [] w) := by
  rw [unrestricted]
  exact seven sail source_ranked ext finite extra .step [] w

/-- The open handler can change halt status between entry and the halted
decoder path, which calls the internal instruction-detail setter. -/
def haltLater : Handler Paths.History := fun name args w =>
  if name = "Halted" ∧ w.reg .branch = 10 then .ok w 1 0
  else Paths.script .normal 0 name args w

theorem six_short :
    run corrected haltLater 6 .step [] (Paths.start 4096) = .outside .depth := by rfl

theorem seven_sufficient :
    Paths.finalPC (Paths.observe (run corrected haltLater 7 .step [] (Paths.start 4096))) =
      some 4100 := by rfl

end NiuePay.TopControl

