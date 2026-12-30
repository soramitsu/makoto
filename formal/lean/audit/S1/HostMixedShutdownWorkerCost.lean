import EchoRecordSafe

/-! Ticks of any returning execution of a straight-line fragment
    with conditionals. Quantify over all advice, so even when the
    shared counters change there is no assumption on the tests. -/
namespace Makoto.S1.EchoLock.Record.Clock
open Schema Raw Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {c : C} {P : Nat → Prop}
    {xs ys : Raw.Block} {t i lo hi u v : Nat} {sp : Span} {k : K}
    {up : Raw.Frame Raw.Block} {test : Operand} {stmt : Stmt}

def Returns (p : Schema.Program) (b : Raw.Budget) (c : C) (P : Nat → Prop) :=
  ∀ cs d, Raw.run source p b c cs = (.returned,d) → P d.ticks

def Next (p : Schema.Program) (b : Raw.Budget) (P : Nat → Prop) (e : Raw.Event Raw.Block) :=
  if continuing e.status then Returns p b e.state P
  else e.status = .returned → P e.state.ticks

theorem before (step : ∀ a, Next p b P (Raw.step source p b a c)) : Returns p b c P := by
  intro cs d hit
  cases cs with
  | nil => simp [Raw.run] at hit
  | cons a cs =>
    have go := step a
    simp only [Raw.run] at hit
    unfold Next at go
    split at go <;> rename_i ready
    · rw [if_pos ready] at hit
      exact go cs d hit
    rw [if_neg ready] at hit
    obtain ⟨done,rfl⟩ := Prod.mk.inj hit
    exact go done

structure Cost (xs : Raw.Block) (lo hi : Nat) : Prop where
  bound : ∀ {p b up tail k t P},
    (∀ j, t + lo ≤ j → j ≤ t + hi →
      Returns p b (cursor up (.block tail :: k) j) P) →
    Returns p b (cursor up (.block (xs ++ tail) :: k) t) P

theorem append (left : Cost xs lo hi) (right : Cost ys u v) :
    Cost (xs ++ ys) (lo + u) (hi + v) := by
  constructor
  intro p b up tail k t P done
  rw [List.append_assoc]
  refine left.bound ?_
  intro i a b
  refine right.bound ?_
  intro j c d
  exact done j (by omega) (by omega)

theorem single (simple : direct stmt.kind) : Cost [stmt] 1 1 := by
  constructor
  intro p b up tail k t P done
  apply before
  intro a
  have op : Raw.plan p a stmt = Raw.atom a := by
    cases stmt with
    | mk kind _ _ => cases kind <;> first | rfl | contradiction
  have plain : locking stmt = false := by
    cases stmt with
    | mk kind _ _ => cases kind <;> first | rfl | contradiction
  simp only [Raw.step,dispatch,cursor,source,uncons,fetch,List.cons_append,List.nil_append,
    plain,Bool.false_and,Bool.false_eq_true,ite_false,op,Raw.atom]
  split
  · simp [Next,stop,continuing]
  split
  · simp [Next,act,stop,continuing]
  exact done _ (Nat.le_refl _) (Nat.le_refl _)

theorem branch (yes : Cost xs lo hi) (no : Cost ys u v) :
    Cost [⟨.If test xs ys,i,sp⟩] (1 + min lo u) (1 + max hi v) := by
  constructor
  intro p b up tail k t P done
  apply before
  intro a
  simp only [Raw.step,dispatch,cursor,source,uncons,fetch,List.cons_append,List.nil_append,
    locking,Bool.false_and,Bool.false_eq_true,ite_false,Raw.plan]
  split
  · simp [Next,stop,continuing]
  split
  · simp [Next,act,stop,continuing]
  have pop : ∀ j, t + (1 + min lo u) ≤ j → j ≤ t + (1 + max hi v) →
      Returns p b (cursor up (.block [] :: .block tail :: k) j) P := by
    intro j low high
    apply before
    intro _
    exact done j low high
  split
  · change Returns p b (cursor up (.block xs :: .block tail :: k) (t+1)) P
    rw [← List.append_nil xs]
    refine yes.bound ?_
    intro j low high
    exact pop j (by omega) (by omega)
  change Returns p b (cursor up (.block ys :: .block tail :: k) (t+1)) P
  rw [← List.append_nil ys]
  refine no.bound ?_
  intro j low high
  exact pop j (by omega) (by omega)

#print axioms before
#print axioms append
#print axioms single
#print axioms branch

end Makoto.S1.EchoLock.Record.Clock
