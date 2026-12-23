import WideMixRestore

/-! Replaying a grant stages the moved box together with all loans,
executes the decoded helper and restores the checked windows. Each
updated cell comes from the box or the original shared byte. -/
namespace Makoto.S1.WideMix
open Forest (Roots State Bytes size)

def invoke (p : Schema.Program) (call : Mixed.Plan) (s : Frame) : Option Frame := do
  let (saved,entry) ← Mixed.prepare s call
  let out ← Chain.runAt p call.id entry
  Mixed.finish call saved out .unit

def donor (a : Roots) (k : Nat) := (a 0)[k]?.getD .unit

variable {q : Shape} {p : Schema.Program} {a : Roots} {k i : Nat} {s : Frame} {x : Int}

theorem Shape.views_ok (ok : q.Safe) (le : k ≤ q.limit) (base : State q.sizes s a) :
    Views q.n (q.views a k) := by
  refine ⟨fun j lt => Chain.part_live ((base.typed j lt).live .read),?_⟩
  intro j lt
  obtain ⟨lo,hi⟩ := Shape.room ok le lt
  exact Chain.part_size lo (by rw [base.len j lt]; exact hi)

theorem donor_ok (b : q.Bounded) (ok : q.Safe) (le : k ≤ q.limit) (base : State q.sizes s a) :
    (q.views a k 0)[0]? = some (donor a k) ∧
    (a 0)[k]? = some (donor a k) ∧ ∃ u, donor a k = .num .u8 u ∧ Ty.u8.Fits u := by
  have lt : 0 < q.n := Nat.lt_of_lt_of_le (by decide) b.1
  obtain ⟨l,h⟩ := Shape.room ok le lt
  rw [← base.len _ lt] at h
  have bound : k < (a 0).length := by omega
  simp only [donor,List.getElem?_eq_getElem bound,Option.getD_some]
  exact ⟨Chain.part_first l h,trivial,base.typed 0 lt _ (List.getElem_mem bound)⟩

theorem invoke_ok (parsed : interpret p = some q) (ok : q.Safe) (le : k ≤ q.limit)
    (base : State q.sizes s a) (ends : CheckedAt q s k q.n)
    (box : s (q.n+3) = some (.box (.num .u8 x))) (small : Ty.u8.Fits x) :
    ∃ t, invoke p (plan q.n) s = some t ∧
      State q.sizes t (changed a k x (donor a k)) ∧
      ∀ j ≥ q.n, t j = if j = q.n+3 then none else s j := by
  have b := (checked parsed).1
  obtain ⟨e,init,views,value⟩ := prepare_ok ok le base ends box
  obtain ⟨hit,_,y,fromRoot,byte⟩ := donor_ok b ok le base
  have copy : (donor a k).allowed .copy = true := by rw [fromRoot]; rfl
  have live : (donor a k).allowed .read = true := by rw [fromRoot]; rfl
  obtain ⟨out,ran,_,_,results⟩ :=
    run_put (checked parsed).2.2 b.1 (Shape.views_ok ok le base) views value hit copy
  obtain ⟨t,finished,roots,off⟩ :=
    finish_ok ok le (saved_state (q := q) base) ends.saved (x := x) results live
  refine ⟨t,?_,⟨roots,?_,?_⟩,?_⟩
  · unfold invoke
    rw [init]
    change (Chain.runAt p 5 e).bind _ = _
    rw [ran]
    exact finished
  · intro j lt
    simp [changed,apply_ite List.length,base.len j lt]
  · intro j lt
    rw [changed]
    split
    · exact base.typed j lt
    apply Forest.Bytes.set (base.typed j lt)
    unfold stored
    split
    · exact ⟨_,rfl,small⟩
    exact ⟨y,fromRoot,byte⟩
  intro j h
  simp only [off j h,saved,eq_comm (a := q.n+3)]

theorem checked_slot (ends : CheckedAt q s k q.n) (lo : q.n+4 ≤ i) (hi : i < slots q.n q.n) :
    ∃ v : Scalar, s i = some (.scalar v) := by
  let j := (i-(q.n+4))/2
  unfold slots at hi
  have step := ends j (by unfold j; omega)
  have idx : ∃ u, index s i = some u := by
    have cases : i = slots q.n j ∨ i = slots q.n j+1 := by unfold slots j; omega
    rcases cases with eq | eq
    · exact ⟨_,eq.symm ▸ step.1⟩
    exact ⟨_,eq.symm ▸ step.2⟩
  obtain ⟨_,idx⟩ := idx
  unfold index at idx
  split at idx
  · exact ⟨_,by assumption⟩
  contradiction

end Makoto.S1.WideMix
