import DataRankedPhase

/-! Extend the original scanner through guards and local bindings.
    At any depth the strict scanner can finish a subexpression on
    its own. A phase transfer must still check all its arguments. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.Phase
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {p : Program} {u : Schedule} {i : Nat} {xs : List Image}
    {M N : Meaning} {facts : Facts} {v : View} {e : Spec} {n : Nat}

def descend (p : Program) (u : Schedule) (i : Nat) (recur : Facts → Spec → Bool)
    (s : Facts) : Spec → Bool
  | ⟨.Call j args,_,_⟩ => scanArgs p u.plan i s args && forward p u i j args
  | ⟨.If c a b,_,_⟩ => recur s c &&
      recur {s with armed := s.armed || guarded (u.plan.key i) true c} a &&
      recur {s with armed := s.armed || guarded (u.plan.key i) false c} b
  | ⟨.Let k a b,_,_⟩ => recur s a && recur (s.bind (u.plan.key i) k.id a) b
  | ⟨.Old a,_,_⟩ | ⟨.Not a,_,_⟩ | ⟨.Neg a,_,_⟩ | ⟨.Lift a,_,_⟩
  | ⟨.SeqLen a,_,_⟩ | ⟨.Field a _,_,_⟩ | ⟨.Some a,_,_⟩ => recur s a
  | ⟨.Binary _ a b,_,_⟩ | ⟨.SeqIndex a b,_,_⟩ | ⟨.SeqPush a b,_,_⟩
  | ⟨.SeqConcat a b,_,_⟩ => recur s a && recur s b
  | ⟨.SeqUpdate a b c,_,_⟩ | ⟨.SeqSubrange a b c,_,_⟩ => recur s a && recur s b && recur s c
  | _ => false

def accepts (p : Program) (u : Schedule) (i : Nat) : Nat → Facts → Spec → Bool
  | 0,s,e => visit p u.plan i s e
  | n+1,s,e => visit p u.plan i s e || descend p u i (accepts p u i n) s e

def check (p : Program) (u : Schedule) (n : Nat) :=
  p.specFns.zipIdx.all fun (f,i) => accepts p u i n (.start false) f.body

theorem preserves (ok : recognized p u.plan = true) (n : Nat) : check p u n = true := by
  apply List.all_eq_true.mpr
  intro pair mem
  have tested := List.all_eq_true.mp ok pair mem
  cases n with
  | zero => exact tested
  | succ n => exact Bool.or_eq_true_iff.mpr (.inl tested)

theorem same (h : Agree p (order p u) M N i xs) (s : Scope p u.plan i xs facts v)
    (ok : accepts p u i n facts e = true) : @mean M p v e = @mean N p v e := by
  induction n generalizing facts v e with
  | zero => exact (restrict h).body e s ok
  | succ n ih =>
    rw [accepts,Bool.or_eq_true] at ok
    rcases ok with strict | more
    · exact (restrict h).body e s strict
    unfold descend at more
    split at more <;> try contradiction
    · obtain ⟨args,pass⟩ := Bool.and_eq_true_iff.mp more
      exact forwarded h s args pass _ _
    · rename_i c a b _ _
      simp only [Bool.and_eq_true] at more
      obtain ⟨⟨cond,yes⟩,no⟩ := more
      change either (@mean M p v c).yes (@mean M p v a) (@mean M p v b) =
        either (@mean N p v c).yes (@mean N p v a) (@mean N p v b)
      rw [ih s cond]
      unfold either
      split
      · rename_i t
        exact ih (s.branch (M := N) (yes := true) (e := c) (by simpa using t)) yes
      · rename_i t
        exact ih (s.branch (M := N) (yes := false) (e := c) (by simpa using t)) no
    · rename_i k a b _ _
      obtain ⟨value,body⟩ := Bool.and_eq_true_iff.mp more
      simp only [mean,ih s value,ih (s.letBound (M := N) k.id a) body]
    · simp only [mean,ih s.before more]
    all_goals
      try simp only [Bool.and_eq_true] at more
      first
      | simp only [mean,ih s more]
      | simp only [mean,ih s more.1,ih s more.2]
      | simp only [mean,ih s more.1.1,ih s more.1.2,ih s more.2]

theorem controlled (ok : check p u n = true) : Controlled p (order p u) := by
  intro i f hit xs M N h
  have test := List.all_eq_true.mp ok (f,i) (List.mem_zipIdx_iff_getElem?.mpr hit)
  exact same h ⟨by simp [Plan.rank,hit],by simp [Facts.start],rfl,fun _ bad => by contradiction⟩ test

theorem interpreted (ok : check p u n = true) :
    Follows p (model p (order p u)) ∧
    ∀ M N, Follows p M → Follows p N → ∀ j args, j < p.specFns.length →
      @Meaning.value M j args = @Meaning.value N j args ∧
      @Meaning.truth M j args = @Meaning.truth N j args :=
  ⟨follows (controlled ok),fun _ _ => unique (controlled ok)⟩

#print axioms preserves
#print axioms same
#print axioms controlled
#print axioms interpreted
end Makoto.S1.Raw.Full.Goal.Ranked.Phase
