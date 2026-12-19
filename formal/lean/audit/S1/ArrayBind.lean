import ArrayPairs
import ArrayRows
import ArrayPlan
import ArrayExecute

/-! Match each reference to the facts established by its own checked
temporary slots, and instantiate slice requirements at the right formal. -/
namespace Makoto.S1.ArrayCall
open Projection Loans

def uses (c : Context) : Loan → Bool
  | ⟨_,⟨0,[.index i]⟩,_,false⟩ =>
    decide (word 64 (.iv i) ∈ c.facts ∧ E.lt (.iv i) (.len (.bv 0)) ∈ c.facts)
  | ⟨_,⟨0,[.range l h]⟩,_,true⟩ =>
    decide (word 64 (.iv l) ∈ c.facts ∧ word 64 (.iv h) ∈ c.facts ∧
      E.le (.iv l) (.iv h) ∈ c.facts ∧ E.le (.iv h) (.len (.bv 0)) ∈ c.facts)
  | _ => false

def available (q : Shape) (c : Context) : Nat × Operand → Bool
  | (_,.copy i) => !q.owns i && decide (word 8 (.iv i) ∈ c.facts)
  | (_,.move i) => q.owns i && decide (word 8 (.iv i) ∈ c.facts ∧ word 64 (.iv i) ∉ c.facts)
  | _ => false

variable {q : Shape} {ρ : Env} {c : Context} {s entry : Frame} {g : Loan} {xs : List Value}

private theorem aligned (facts : Holds ρ c.facts)
    (model : ∀ i, word 64 (.iv i) ∈ c.facts → s i = some (.num .usize (ρ.ints i)))
    {i : Nat} (mem : word 64 (.iv i) ∈ c.facts) : Aligned ρ s i := by
  have ok : Word 64 (ρ.ints i) := (word_iff _ _ _).mp (facts _ mem)
  have fits : Ty.usize.Fits (ρ.ints i) := ok
  exact ⟨by simp [index,model i mem,Value.num,guard,fits],ok.1⟩

theorem uses_linked (facts : Holds ρ c.facts)
    (model : ∀ i, word 64 (.iv i) ∈ c.facts → s i = some (.num .usize (ρ.ints i)))
    (size : xs.length = (ρ.lists 0).length) (ok : uses c g = true) :
    Linked ρ s xs.length g := by
  unfold uses at ok
  split at ok
  · rename_i i j ex
    obtain ⟨mem,test⟩ := of_decide_eq_true ok
    have hi : ρ.ints j < (ρ.lists 0).length := facts _ test
    have pos := aligned facts model mem
    exact ⟨.elem i ex pos.1 (by have := pos.2; omega),pos⟩
  · rename_i i l h ex
    obtain ⟨ml,mh,order,bound⟩ := of_decide_eq_true ok
    have le : ρ.ints l ≤ ρ.ints h := facts _ order
    have hi : ρ.ints h ≤ (ρ.lists 0).length := facts _ bound
    have a := aligned facts model ml
    have b := aligned facts model mh
    exact ⟨.range i ex ⟨l,h,(ρ.ints l).toNat,(ρ.ints h).toNat⟩ a.1 b.1
      (by dsimp; omega) (by dsimp; omega),a,b⟩
  · contradiction

theorem saved_sizes (model : Models q ρ s c)
    (ok : q.plan.values.all (available q c) = true)
    (i : Nat) (mem : word 64 (.iv i) ∈ c.facts) :
    Mixed.caller s q.plan i = some (.num .usize (ρ.ints i)) := by
  have safe : q.plan.moved i = false := by
    apply List.any_eq_false.mpr
    rintro ⟨j,o⟩ m
    have h := List.all_eq_true.mp ok _ m
    cases o <;> simp [Mixed.moving,available] at h ⊢
    grind
  simp [Mixed.caller,safe,model.2.1 i mem]

theorem value_live {b : Nat × Operand} (model : Models q ρ s c)
    (ok : available q c b = true) : ∃ x t, operand s b.2 = some (x,t) := by
  rcases b with ⟨j,o⟩
  cases o <;> simp [available] at ok
  all_goals simp [operand,readSlot,model.2.2 _ (by first | exact ok.2 | exact ok.2.1),
    Shape.byte,ok.1,Value.num,Value.allowed,Value.mustCopy,guard, show (Access.read != Access.copy) = true by rfl]

theorem moved_boxes (model : Models q ρ s c)
    (ok : q.plan.values.all (available q c) = true) (bound : Mixed.Bound s q.plan entry) :
    ∀ i j, (i,.move j) ∈ q.plan.values → ∃ x : Int, entry i = some (.box (.num .u8 x)) := by
  intro i j mem
  have h := List.all_eq_true.mp ok _ mem
  simp [available] at h
  obtain ⟨v,t,op,slot⟩ := bound.values _ mem
  simp [operand,readSlot,model.2.2 _ h.2.1,Shape.byte,h.1,Value.num,
    Value.allowed,Value.mustCopy,guard, show (Access.read != Access.copy) = true by rfl] at op
  exact ⟨ρ.ints j,by rw [slot,← op.1]; rfl⟩

private theorem positive {i : Nat} (gs : List Loan)
    (ok : (requirement gs i).eval ρ 0) :
    ∃ g ∈ gs, g.formal = i ∧ ∃ l h, g.place.path = [.range l h] ∧ ρ.ints l < ρ.ints h := by
  unfold requirement at ok
  generalize seen : gs.find? (fun g => g.formal == i) = result at ok
  split at ok
  · rename_i a r l h ex view
    have nz : (0 : Int) < ↑(V2.list_slice (ρ.lists 0) (ρ.ints l) (ρ.ints h)).length := ok
    simp [V2.list_slice] at nz
    have found := List.find?_some seen
    exact ⟨_,List.mem_of_find?_eq_some seen,beq_iff_eq.mp found,
      l,h,rfl,by omega⟩
  · exact False.elim ((Int.lt_irrefl 0) ok)

theorem needs_entry (bound : Mixed.Bound s q.plan entry)
    (root : Mixed.caller s q.plan 0 = some (.array xs))
    (loans : ∀ g ∈ q.plan.loans, Linked ρ (Mixed.caller s q.plan) xs.length g)
    (pre : Holds ρ (q.needs.map (requirement q.plan.loans))) :
    ∀ i ∈ q.needs, ∃ ys, entry i = some (.array ys) ∧ 0 < ys.length := by
  intro i need
  obtain ⟨g,mem,formal,l,h,path,lt⟩ := positive _ (pre _ (List.mem_map_of_mem need))
  obtain ⟨v,read,eq⟩ := bound.loans g mem
  rw [← formal]
  obtain ⟨valid,agree⟩ := loans g mem
  cases valid with
  | elem => simp [Window.atIndex] at path
  | range j ex a left right ord size =>
    simp only [Window.slice,List.cons.injEq,Proj.range.injEq] at path
    obtain ⟨⟨rfl,rfl⟩,_⟩ := path
    change Aligned ρ (Mixed.caller s q.plan) a.start ∧ Aligned ρ (Mixed.caller s q.plan) a.stop at agree
    rw [agree.1.value left,agree.2.value right] at lt
    rw [Window.read_slice root left right ord size] at read
    split at read
    · cases read
      exact ⟨_,eq,by rw [Range.slice_length ord size]; omega⟩
    · contradiction

end Makoto.S1.ArrayCall
