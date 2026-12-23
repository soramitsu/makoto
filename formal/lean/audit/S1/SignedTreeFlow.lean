import SignedTreeDecode

/-! Recover each operation's actual RHS and both operands of all three
loans from an accepted table. The decoder must have used the same slots
that the execution proof reads, even for a reused earlier result. -/
namespace Makoto.S1.SignedTree
open Windows

set_option maxHeartbeats 1200000

variable {p : Schema.Program} {q : Shape} {s : Schema.Stmt} {o : Op} {i j k : Nat}

def Op.core (q : Shape) : Op → Schema.Rvalue
  | .count i => .Cast (.Copy (q.base+3*i)) .I64 false
  | .add x y => .Binary .Add (.Copy (q.slot x)) (.Copy (q.slot y))
  | .sub x y => .Binary .Sub (.Copy (q.slot x)) (.Copy (q.slot y))
  | .mul x y => .Binary .Mul (.Copy (q.slot x)) (.Copy (q.slot y))
  | .div x y => .Binary .Div (.Copy (q.slot x)) (.Copy (q.slot y))
  | .rem x y => .Binary .Rem (.Copy (q.slot x)) (.Copy (q.slot y))

theorem ref_slot (h : reference q i = some j) : i = q.slot j := by
  unfold reference at h
  obtain ⟨_,g,eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  simpa [guard] using g

theorem operation_source (h : operation q s i = some o) :
    ∃ span, s = ⟨.Let (q.start+i) (o.core q),5*q.loops.length+i,span⟩ := by
  unfold operation at h
  split at h
  · obtain ⟨_,g,eq⟩ := Option.bind_eq_some_iff.mp h
    simp only [guard,Bool.and_eq_true,beq_iff_eq] at g
    split at g
    · rename_i ids
      split at eq
      · obtain ⟨_,ok,out⟩ := Option.bind_eq_some_iff.mp eq
        cases out
        simp only [guard,beq_iff_eq] at ok
        split at ok
        · rename_i source
          exact ⟨_,by rw [ids.1,ids.2,Op.core,← source]⟩
        contradiction
      all_goals first
        | contradiction
        | obtain ⟨_,left,rest⟩ := Option.bind_eq_some_iff.mp eq
          obtain ⟨_,right,out⟩ := Option.bind_eq_some_iff.mp rest
          cases out
          exact ⟨_,by rw [ids.1,ids.2,Op.core,← ref_slot left,← ref_slot right]⟩
    contradiction
  contradiction

theorem conversion_source (h : conversion q s i = some j) :
    ∃ span, s = ⟨.Let (q.first+i) (.Cast (.Copy (q.slot j)) .Usize false),
      5*q.loops.length+q.ops.length+i,span⟩ := by
  unfold conversion at h
  split at h
  · obtain ⟨_,g,eq⟩ := Option.bind_eq_some_iff.mp h
    simp only [guard,Bool.and_eq_true,beq_iff_eq] at g
    split at g
    · rename_i ids
      exact ⟨_,by rw [ids.1,ids.2,← ref_slot eq]⟩
    contradiction
  contradiction

private theorem mapped {α β : Type} {f : α → Option β} {xs : List α} {ys : List β} {a : β}
    (ok : xs.mapM f = some ys) (at_i : ys[i]? = some a) :
    ∃ x, xs[i]? = some x ∧ f x = some a := by
  induction xs generalizing ys i with
  | nil =>
    simp at ok
    simp [ok] at at_i
  | cons x xs ih =>
    cases one : f x <;> cases rest : xs.mapM f <;> simp [List.mapM_cons,one,rest] at ok
    subst ys
    cases i with
    | zero => simp at at_i; subst_vars; exact ⟨x,rfl,one⟩
    | succ j =>
      obtain ⟨u,eq,hit⟩ := ih rest (i := j) (by simpa using at_i)
      exact ⟨u,by simpa using eq,hit⟩

private theorem mapped_slot {α : Type} {f : Schema.Stmt → Nat → Option α}
    {xs : List Schema.Stmt} {ys : List α} {y : α}
    (read : (xs.take k).zipIdx.mapM (fun (s,i) => f s i) = some ys)
    (hit : ys[i]? = some y) : ∃ s, xs[i]? = some s ∧ f s i = some y := by
  obtain ⟨⟨s,j⟩,at_s,eq⟩ := mapped read hit
  simp only [List.getElem?_zipIdx,List.getElem?_take,Nat.zero_add] at at_s
  split at at_s
  · rename_i lt
    cases pos : xs[i]? <;> simp [pos] at at_s
    exact ⟨s,by rw [← at_s.1],by rw [at_s.2]; exact eq⟩
  simp at at_s

def Flow (q : Shape) (xs : List Schema.Stmt) :=
  (∀ (i : Nat) (o : Op), q.ops[i]? = some o → ∃ span,
    xs[i]? = some ⟨.Let (q.start+i) (o.core q),5*q.loops.length+i,span⟩) ∧
  (∀ j : Nat, j < 6 → ∃ span, xs[q.ops.length+j]? = some ⟨.Let (q.first+j)
    (.Cast (.Copy (q.slot (q.ends.slot j))) .Usize false),5*q.loops.length+q.ops.length+j,span⟩)

theorem endpoint_flow (h : interpret p = some q) :
    ∃ xs, Parsed p q xs ∧ Flow q xs := by
  obtain ⟨xs,ok⟩ := parsed h
  refine ⟨xs,ok,?_,?_⟩
  · intro i o at_i
    obtain ⟨s,pos,read⟩ := mapped_slot ok.2.1 at_i
    obtain ⟨span,rfl⟩ := operation_source read
    exact ⟨span,pos⟩
  intro j lt
  have at_j : [q.ends.a,q.ends.b,q.ends.d,q.ends.e,q.ends.f,q.ends.g][j]? =
      some (q.ends.slot j) := by
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨s,pos,read⟩ := mapped_slot ok.2.2.1 at_j
  obtain ⟨span,rfl⟩ := conversion_source read
  rw [List.getElem?_drop] at pos
  exact ⟨span,pos⟩

end Makoto.S1.SignedTree
