import DynamicTotal
import DynamicDecode

/-! The decoded shape determines both the full inventory and the frame
computation. The theorem uses the actual issued assertions only through
the validity of the matching ordered rows. -/
namespace Makoto.S1.Dynamic
open Windows Projection

theorem Shape.execute {q : Shape} (bounded : q.Bounded) (safe : q.Safe) : q.Correct := by
  rcases q with ⟨n,x,m,f⟩
  obtain ⟨size,small,_,legal⟩ := bounded
  obtain ⟨first,ok⟩ := safe
  change n ≤ 65535 at size
  change x < 256 at small
  change Mode.first m at first
  intro s xs i source len live idx _ pre
  change xs.length = n at len
  subst n
  cases f with
  | branch l =>
    change Mode.Covers m xs.length l at ok
    have fit : l < 2^64 := legal.2
    obtain ⟨t,run,root,frame⟩ := guarded_ok first small fit source live idx size ok
    refine ⟨t,_,run,root,frame,?_,?_⟩
    · split <;> simp
    · intro j
      simp only [Form.changes]
      by_cases hit : i < l
      · rw [if_pos hit]
        constructor
        · rintro ⟨_,rfl⟩
          exact List.getElem?_set_self (by have := ok.1; have := ok.2; omega)
        · intro miss
          exact List.getElem?_set_ne (by rintro rfl; exact miss ⟨hit,rfl⟩)
      · simp [hit]
  | loop l v d =>
    change l ≤ v ∧ d = 1 ∧ Mode.Covers m xs.length v at ok
    obtain ⟨start,rfl,cap⟩ := ok
    change i ≤ l at pre
    have cover : Mode.Covers m xs.length i :=
      ⟨Nat.le_trans pre (Nat.le_trans start cap.1),cap.2⟩
    let init := setSlot s 2 (some (.num .usize i))
    have saved : Stable s init := ⟨rfl,fun _ h => slot_frame _ _ (by omega)⟩
    obtain ⟨t,run,root,frame⟩ := rounds_ok (s := init) (k := i) first small source live
      (if_pos rfl) size cover
    obtain ⟨len,all⟩ := painted_exact (x := x) (Nat.le_trans cover.1 cover.2)
    refine ⟨t,_,?_,root,saved.trans frame,len,?_⟩
    · intro fuel enough
      simp only [Shape.run,init_copy ⟨6,0⟩ idx,Bind.bind,Except.bind]
      exact run fuel enough
    · intro j
      simp only [Form.changes,all]
      exact ⟨fun hit => if_pos hit,fun miss => if_neg miss⟩
  | recur l d =>
    change d = 1 ∧ Mode.Covers m xs.length l at ok
    obtain ⟨rfl,cap⟩ := ok
    change i ≤ l at pre
    have cover : Mode.Covers m xs.length i := ⟨Nat.le_trans pre cap.1,cap.2⟩
    obtain ⟨t,run,root,frame⟩ := descent_ok first small source live idx size cover
    obtain ⟨len,all⟩ := painted_exact (x := x) (Nat.le_trans cover.1 cover.2)
    refine ⟨t,_,run,root,frame,len,?_⟩
    intro j
    simp only [Form.changes,all]
    exact ⟨fun hit => if_pos hit,fun miss => if_neg miss⟩

variable {bytes : CoreBytes.Bytes} {s : Shape} {v : Inventory}

theorem matches_iff (source : CoreBytes.Projected bytes decode s) (seen : Matches s v) :
    Valid v.rows ↔ s.Safe := by
  obtain ⟨_,_,read,_⟩ := projected source
  rw [← seen.raw]
  exact Shape.iff_safe (bounded read)

theorem released (source : CoreBytes.Projected bytes decode s)
    (seen : Matches s v) (valid : Valid v.rows) :
    ∀ q, CoreBytes.Projected bytes decode q → q.Correct := by
  intro q read
  cases source.unique read
  obtain ⟨_,_,ok,_⟩ := projected source
  exact Shape.execute (bounded ok) ((matches_iff source seen).mp valid)

theorem refused {original : Inventory} {raw : CoreBytes.Bytes} {t : Shape}
    (old : CoreBytes.Projected raw decode t) (passed : Valid original.rows)
    (prior : Matches t original) (source : CoreBytes.Projected bytes decode s)
    (seen : Matches s v) (unsafeShape : ¬ s.Safe) :
    ¬ Valid v.rows ∧ bytes ≠ raw ∧ v.rows ≠ original.rows ∧ ¬ Matches s original := by
  have fail : ¬ Valid v.rows := fun h => unsafeShape ((matches_iff source seen).mp h)
  have rows : v.rows ≠ original.rows := fun eq => fail (eq.symm ▸ passed)
  refine ⟨fail,?_,rows,fun h => rows (seen.raw.symm.trans h.raw)⟩
  intro eq
  subst raw
  cases source.unique old
  exact rows (seen.raw.symm.trans prior.raw)

end Makoto.S1.Dynamic
