import TaskRights

/-! Preservation across each table operation used by the scheduler. -/

namespace Makoto.S1.Tasks.Rights

variable {Q V : Type} {R : RightsOf Q} {r : Pool Q V} {i j : TaskId}
  {q dest child : Q} {t root tag : Tag} {x : Ticket} {s : Spec Q V}

theorem Good.finish (g : Good R r) (active : r.tasks.read i = some (.live t q)) (v : V) :
    Good R { r with tasks := r.tasks.put i (some (.done t v)) } := by
  have sub : ∀ k z, Holds R { r with tasks := r.tasks.put i (some (.done t v)) } k z →
      Holds R r k z := by
    intro k z h
    by_cases eq : k = i
    · simp [Holds,Table.put,eq] at h
    · simpa [Holds,Table.put,eq] using h
  apply g.restrict sub
  intro k z held
  have p := g.present _ _ (sub _ _ held)
  cases z with
  | cell => exact p
  | worker l u =>
    refine ⟨p.1,?_⟩
    by_cases eq : l = i
    · subst l
      rcases p.2 with ⟨_,read⟩ | ⟨_,read⟩ <;> rw [active] at read <;> cases read
      exact .inr ⟨v,by simp [Table.put]⟩
    · simpa [Table.put,eq] using p.2

theorem Good.reap (g : Good R r)
    (gone : ∀ k y, Holds R r k y → y.key ≠ .worker j) :
    Good R { r with tasks := r.tasks.put j none } := by
  have sub : ∀ k z, Holds R { r with tasks := r.tasks.put j none } k z → Holds R r k z := by
    intro k z h
    by_cases eq : k = j
    · simp [Holds,Table.put,eq] at h
    · simpa [Holds,Table.put,eq] using h
  apply g.restrict sub
  intro k z h
  have held := sub _ _ h
  have p := g.present _ _ held
  cases z with
  | cell => exact p
  | worker l u =>
    have ne : l ≠ j := fun eq => gone _ _ held (congrArg Key.worker eq)
    exact ⟨p.1,by simpa [Table.put,ne] using p.2⟩

theorem Good.free (g : Good R r)
    (gone : ∀ k y, Holds R r k y → y.key ≠ .cell j) :
    Good R (r.replaceCell j none) := by
  apply g.restrict (after := r.replaceCell j none) (fun _ _ h => h)
  intro k z h
  have p := g.present _ _ h
  cases z with
  | worker => exact p
  | cell l kind u b =>
    have ne : l ≠ j := fun eq => gone _ _ h (congrArg Key.cell eq)
    simpa [Present,Pool.replaceCell,Table.put,ne] using p

theorem Good.write (g : Good R r) {kind : Kind} {v : V}
    (found : r.cells.read j = some ⟨kind,t,v⟩) (w : V) :
    Good R (r.replaceCell j (some ⟨kind,t,w⟩)) := by
  apply g.restrict (after := r.replaceCell j (some ⟨kind,t,w⟩)) (fun _ _ h => h)
  intro k z h
  have p := g.present _ _ h
  cases z with
  | worker => exact p
  | cell l kind' u b =>
    by_cases eq : l = j
    · subst l
      obtain ⟨_,read⟩ := p
      rw [found] at read
      cases read
      exact ⟨w,by simp [Pool.replaceCell,Table.put]⟩
    · simpa [Present,Pool.replaceCell,Table.put,eq] using p

theorem Good.allocate (g : Good R r) (valid : r.Valid s root)
    (active : r.tasks.read i = some (.live t q)) {c : Cell V} {b : Bool}
    (add : Add R q dest (.cell r.cells.next c.kind c.tag b)) :
    Good R { r.resume i t dest with cells := r.cells.push c } := by
  let out := { r.resume i t dest with cells := r.cells.push c }
  have origin : ∀ k z, Holds R out k z →
      Holds R r k z ∨ (k = i ∧ z = .cell r.cells.next c.kind c.tag b) := by
    intro k z h
    change Holds R (r.resume i t dest) k z at h
    rcases h.resume with ⟨rfl,here⟩ | ⟨_,other⟩
    · rcases add _ here with keep | fresh
      · exact .inl ⟨_,_,active,keep⟩
      · exact .inr ⟨rfl,fresh⟩
    · exact .inl other
  have ranked : ∃ rank, Ranked R out rank := by
    obtain ⟨rank,order⟩ := g.order
    refine ⟨rank,?_⟩
    intro k l u h
    rcases origin _ _ h with old | ⟨_,impossible⟩
    · exact order _ _ _ old
    · cases impossible
  apply g.transfer i id _ (fun _ _ _ _ _ _ _ _ h => h) ranked
  · intro k z h
    rcases origin _ _ h with held | ⟨_,rfl⟩
    · have p := g.present _ _ held
      cases z with
      | worker => exact p.resume active dest
      | cell l k t b =>
        have ne : l ≠ r.cells.next := Nat.ne_of_lt (p.bound valid)
        simpa [out,Present,Table.push,Table.put,ne] using p
    · exact ⟨c.value,by simp [out,Table.push,Table.put]⟩
  · intro k z h
    rcases origin _ _ h with held | ⟨eq,rfl⟩
    · exact .inl held
    · exact .inr ⟨eq,g.freshCell valid _ _ _⟩

def fork (r : Pool Q V) (i t : Nat) (dest : Q) (tag : Tag) (child : Q) : Pool Q V :=
  { r with tasks := (r.resume i t dest).tasks.push (.live tag child) }

theorem Good.spawn (g : Good R r) (valid : r.Valid s root)
    (active : r.tasks.read i = some (.live t q))
    (childKeep : Keep R q child)
    (add : Add R q dest (.worker r.tasks.next tag))
    (apart : Apart R dest child) :
    Good R (fork r i t dest tag child) := by
  let out := fork r i t dest tag child
  let src := fun k => if k = r.tasks.next then i else k
  have bound := (valid.tasks.2 _ _ active).1
  have ne := Nat.ne_of_lt bound.2
  have main : r.tasks.next ≠ mainId :=
    (Nat.ne_of_lt (Nat.lt_of_le_of_lt bound.1 bound.2)).symm
  have parentLive : out.tasks.read i = some (.live t dest) := by
    simp [out,fork,Table.push,Table.put,Pool.resume,ne]
  have childLive : out.tasks.read r.tasks.next = some (.live tag child) := by
    simp [out,fork,Table.push,Table.put,Pool.resume]
  have origin : ∀ k z, Holds R out k z →
      Holds R r (src k) z ∨ (k = i ∧ z = .worker r.tasks.next tag) := by
    intro k z h
    by_cases kid : k = r.tasks.next
    · subst k
      simp only [src,if_pos rfl]
      exact .inl ⟨_,_,active,childKeep _ (h.at_live childLive)⟩
    simp only [src,if_neg kid]
    by_cases parent : k = i
    · subst k
      rcases add _ (h.at_live parentLive) with keep | fresh
      · exact .inl ⟨_,_,active,keep⟩
      · exact .inr ⟨rfl,fresh⟩
    exact .inl (by simpa [Holds,out,fork,Pool.resume,Table.push,Table.put,kid,parent] using h)
  apply g.transfer i src
  · intro k z h
    rcases origin _ _ h with held | ⟨eq,rfl⟩
    · exact .inl held
    · exact .inr ⟨eq,g.freshTask valid _⟩
  · intro k l a b left right eq ex same
    dsimp [src] at same
    split at same <;> split at same
    · exact (by assumption : k = r.tasks.next).trans (by assumption : l = r.tasks.next).symm
    · subst l
      subst k
      exact False.elim ((apart _ _ (right.at_live parentLive) (left.at_live childLive) eq.symm).2 ex)
    · subst k
      subst l
      exact False.elim ((apart _ _ (left.at_live parentLive) (right.at_live childLive) eq).1 ex)
    · exact same
  · -- Insert the child immediately above the parent. Previously held
    -- worker rights still point strictly above both of them.
    obtain ⟨rank,order⟩ := g.order
    let rank' := fun k => if k = r.tasks.next then 2 * rank i + 1 else 2 * rank k
    refine ⟨rank',?_⟩
    intro k l u h
    rcases origin _ _ h with old | ⟨eq,fresh⟩
    · have higher := order _ _ _ old
      have diff : l ≠ r.tasks.next := Nat.ne_of_lt ((g.present _ _ old).bound valid)
      by_cases kid : k = r.tasks.next
      · simp only [rank',src,if_pos kid,if_neg diff] at higher ⊢
        omega
      · simp only [rank',src,if_neg kid,if_neg diff] at higher ⊢
        omega
    · cases fresh
      subst k
      simp [rank',ne]
  · intro k z h
    rcases origin _ _ h with held | ⟨_,rfl⟩
    · have p := g.present _ _ held
      cases z with
      | cell => exact p
      | worker l u =>
        have diff : l ≠ r.tasks.next := Nat.ne_of_lt (p.bound valid)
        simpa [Present,fork,Table.push,Pool.resume,Table.put,diff] using p.resume active dest
    · exact ⟨main,.inl ⟨child,childLive⟩⟩

end Makoto.S1.Tasks.Rights
