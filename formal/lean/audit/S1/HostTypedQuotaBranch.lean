import HostTypedQuotaBound

/-! An unbounded host choice can select a natural number in one
    transition. The only remaining thread then counts down and
    returns zero. Each response gives an exact finite deadline. -/
namespace Makoto.S1.Tasks.Duration.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

abbrev Frame := Option Nat
abbrev Point := State Frame Nat Nat

def solo (q : Frame) : Pool Frame Nat := ⟨Table.empty.push (.live 0 q),Table.empty⟩
def atFrame (q : Frame) : Point := .running (solo q)
def machine : Machine Frame Nat Nat where
  dispatch
    | none => .host (fun _ => True) some
    | some 0 => .ret 0
    | some (k+1) => .next (some k)
  wrap _ := Nat.add

variable {q : Frame} {t : Point} {k n : Nat}

theorem install (q v : Frame) : (solo q).resume 1 0 v = solo v := by
  simp only [solo,Pool.resume,Table.put,Table.push,Table.empty]
  congr 2
  funext i
  split <;> rfl

theorem fires : Step machine (atFrame q) t ↔
    Fire machine (solo q) 1 0 (machine.dispatch q) t := by
  constructor
  · intro step
    cases step with
    | @schedule _ i tag v _ live fire =>
      simp only [solo,Table.push,Table.put,Table.empty] at live
      split at live
      next eq =>
        subst i
        cases live
        exact fire
      contradiction
  exact fun fire => .schedule (i := 1) (t := 0) (q := q) rfl fire

theorem response : Step machine (atFrame none) t ↔ ∃ n, t = atFrame (some n) := by
  rw [fires]
  constructor
  · intro h
    change Fire machine _ _ _ (.host (fun _ => True) some) _ at h
    cases h with
    | @host _ _ x _ => exact ⟨x,congrArg State.running (install _ _)⟩
  rintro ⟨n,rfl⟩
  unfold atFrame
  rw [← install none (some n)]
  exact Fire.host (x := n) trivial

theorem tick : Step machine (atFrame (some (k+1))) t ↔ t = atFrame (some k) := by
  rw [fires]
  constructor
  · intro h
    change Fire machine _ _ _ (.next (some k)) _ at h
    cases h
    exact congrArg State.running (install _ _)
  rintro rfl
  unfold atFrame
  rw [← install (some (k+1)) (some k)]
  exact .next

theorem zero : Step machine (atFrame (some 0)) t ↔ t = .exit 0 := by
  rw [fires]
  constructor
  · intro h
    change Fire machine _ _ _ (.ret 0) _ at h
    cases h with
    | exit => rfl
    | finish other => exact (other rfl).elim
  rintro rfl
  exact .exit rfl

theorem time : Bound.finishes machine (· = 0) n (atFrame (some k)) ↔ k < n := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => exact iff_of_false (fun h => h) (by omega)
    | succ n =>
      refine ⟨fun _ => Nat.zero_lt_succ _,fun _ => ⟨⟨_,zero.mpr rfl⟩,?_⟩⟩
      intro t act
      cases zero.mp act
      rw [Bound.finishes]
  | succ k ih =>
    cases n with
    | zero => exact iff_of_false (fun h => h) (by omega)
    | succ n =>
      constructor
      · exact fun ok => Nat.succ_lt_succ (ih.mp (ok.2 _ (tick.mpr rfl)))
      intro lt
      refine ⟨⟨_,tick.mpr rfl⟩,?_⟩
      intro t act
      cases tick.mp act
      exact ih.mpr (Nat.lt_of_succ_lt_succ lt)

#print axioms install
#print axioms fires
#print axioms response
#print axioms tick
#print axioms zero
#print axioms time
end Makoto.S1.Tasks.Duration.Unbounded
