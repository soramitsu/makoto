import BlendContext
import BlendNestedFork

/-! The branch predicate is determined by the byte in the current root.
For a continuation, lay out just the selected arm's premises, padding
the other arm's declaration positions. -/
namespace Makoto.S1.Blend.Actual
open Projection
open Forest (Cursor Roots Piece size modified)
open Dispatch (takeYes)
open Multi (Cell Fills fills_cons scalar bit fit)
open Cross (Facts Vars)

variable {q : Shape} {d : Input q} {s w : Cursor} {a b : Roots}
  {k i r o t : Nat} {ρ : Env} {vs : Vars} {hs : Facts} {P : Env → Prop}

theorem Reach.guard_bound (pre : Reach d s i k a hs) (legal : Legal q.sizes a)
    (root : r < q.sizes.length) (good : Valid ((load s i r o).emit vs hs)) :
    k+o < size q.sizes r := by
  obtain ⟨τ,⟨prior,h⟩,lay,_⟩ := pre [scalar (k+o)] (fun _ => none)
  have val : τ.ints s.base = ↑(k+o) := (fills_cons.mp lay).1.1
  obtain ⟨first,last⟩ := valid_cons.mp good
  have eq : (Cross.add i o).eval τ 0 = ↑(k+o) := by simp [Cross.add,E.eval,h.idx]
  have small := (word_iff _ _ (Cross.add i o)).mp (first _ prior)
  rw [eq] at small
  have add : Holds τ (Cross.asNum s.base (Cross.add i o)) := by
    rw [Cross.asNum_iff,eq]
    exact ⟨val,by rw [val]; exact small⟩
  have high : τ.ints s.base < ↑(τ.lists (s.root r)).length :=
    (valid_cons.mp last).1 τ (holds_append.mpr ⟨prior,add⟩)
  rwa [val,h.roots.lengths legal r root,Int.ofNat_lt] at high

def Reading (s : Cursor) (i r o t : Nat) (side : Bool) (τ : Env) :=
  Holds τ (load s i r o).facts ∧
  τ.flags (s.base+3) = decide (τ.ints (s.base+2) < ↑t) ∧ τ.flags (s.base+3) = side

theorem sample (bound : q.Bounded) (legal : Legal q.sizes a)
    (root : r < q.sizes.length) (safe : k+o < size q.sizes r) (t : Nat)
    (pre : Space s.base P) (given : ∀ τ, P τ → Here d s i k a τ) :
    Space (s.base+4) fun τ => P τ ∧ Reading s i r o t (takeYes r o t k a) τ := by
  obtain ⟨_,st⟩ := legal
  have lt : k+o < (a r).length := by rw [st.len _ root]; exact safe
  obtain ⟨v,eq,ok⟩ := st.typed _ root _ (List.getElem_mem lt)
  let cells : List Cell := [scalar (k+o),scalar (k+o),{number := v},bit (decide (v < ↑t))]
  apply (pre.fill cells (v := s.base+4) rfl).map
  rintro τ ⟨h,lay,_⟩
  have e := given τ h
  simp only [cells,fills_cons,Cell.read,bit,scalar] at lay
  obtain ⟨⟨x,_⟩,⟨y,_⟩,⟨z,_⟩,⟨_,flag,_⟩,_⟩ := lay
  have small := Forest.array_size_bound bound.1 root
  have wordOk := fit (k := k+o) (by omega)
  refine ⟨h,?_,by rw [flag,z],?_⟩
  · have value : Makoto.Seq.get (data a r) ↑(k+o) = v := by
      simp only [data,Makoto.Seq.get,if_pos (Int.natCast_nonneg _),Int.toNat_natCast,
        List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem lt,eq]
      rfl
    have len : Makoto.Seq.len (data a r) = ↑(size q.sizes r) := by
      simp [Makoto.Seq.len,data,st.len _ root]
    simp only [load,Dispatch.load,holds_append,Cross.asNum_iff,holds_cons,holds_nil,and_true,
      word_iff,Cross.add,E.eval,e.idx,x,y,z,e.roots r root]
    rw [value,len]
    exact ⟨⟨⟨Int.natCast_add ..,wordOk⟩,True.intro,wordOk⟩,Int.ofNat_lt.mpr safe,rfl,ok⟩
  rw [flag,takeYes,List.getElem?_eq_getElem lt,eq]
  rfl

theorem Reach.arm {side : Bool} (pre : Reach d s i k a hs) (bound : q.Bounded)
    (legal : Legal q.sizes a) (root : r < q.sizes.length) (safe : k+o < size q.sizes r)
    (take : takeYes r o t k a = side) (base : w.base = s.base+4) (same : w.root = s.root) :
    Reach d w i k a (hs ++ (load s i r o).facts ++
      [Multi.guardFact (s.base+3) (s.base+2) t,Cross.test (s.base+3) side]) := by
  unfold Reach
  rw [base]
  apply (sample bound legal root safe t pre (d := d) (fun _ h => h.2)).map
  rintro τ ⟨⟨prior,ctx⟩,read,flag,eq⟩
  exact ⟨holds_append.mpr ⟨holds_append.mpr ⟨prior,read⟩,
    holds_cons.mpr ⟨flag,Cross.holds_one.mpr (eq.trans take)⟩⟩,ctx.input,ctx.idx,same.symm ▸ ctx.roots⟩

theorem Plan.fork {y z w : Piece} (bound : q.Bounded) (legal : Legal q.sizes a)
    (root : r < q.sizes.length) (safe : k+o < size q.sizes r)
    (wy : s.base+4 ≤ y.next.base) (ww : y.next.base ≤ w.next.base)
    (yes : takeYes r o t k a = true → Plan d (load s i r o).next.enter i k a b y)
    (no : takeYes r o t k a = false → Plan d {y.next with root := s.root} i k a b w) :
    Plan d s i k a b ((load s i r o).seq ((load s i r o).next.join (s.base+2) t
      (modified q.sizes.length y.next w.next) y z w)) := by
  let js := modified q.sizes.length y.next w.next
  intro P pre given
  let R := fun τ => P τ ∧ Reading s i r o t (takeYes r o t k a) τ
  have test : Space (s.base+4) R := sample bound legal root safe t pre given
  have arms : Space w.next.base (fun τ => R τ ∧
      (τ.flags (s.base+3) = true → Holds τ y.facts ∧ Recorded τ q.sizes y.next.root b) ∧
      (τ.flags (s.base+3) = false → Holds τ w.facts ∧ Recorded τ q.sizes w.next.root b)) := by
    cases flag : takeYes r o t k a with
    | true =>
      have h := yes flag R test (fun τ e => by
        have ctx := given τ e.1
        exact ⟨ctx.input,ctx.idx,ctx.roots⟩)
      apply (h.pad ww).map
      rintro τ ⟨ok,hf,hb⟩
      exact ⟨ok,fun _ => ⟨hf,hb.roots⟩,fun e => False.elim
        (Bool.false_ne_true (e.symm.trans (ok.2.2.2.trans flag)))⟩
    | false =>
      have h := no flag R (test.pad wy) (fun τ e => by
        have ctx := given τ e.1
        exact ⟨ctx.input,ctx.idx,ctx.roots⟩)
      apply h.map
      rintro τ ⟨ok,hf,hb⟩
      exact ⟨ok,fun e => False.elim
        (Bool.false_ne_true ((ok.2.2.2.trans flag).symm.trans e)),fun _ => ⟨hf,hb.roots⟩⟩
  apply (arms.fill (arrays b js) (v := w.next.base + js.length) (by simp [arrays])).map
  rintro τ ⟨⟨⟨h,read,flag,_⟩,l,r⟩,slots,_⟩
  have ctx := given τ h
  refine ⟨h,holds_append.mpr ⟨read,Forest.join_iff.mpr ⟨flag,fun v => (l v).1,
    fun v => (r v).1,Forest.choices_iff.mpr ?_⟩⟩,ctx.input,ctx.idx,?_⟩
  · intro j mem
    have hj := List.mem_range.mp (List.mem_filter.mp mem).1
    exact ⟨fun v => (arrays_at slots mem).trans ((l v).2 j hj).symm,
      fun v => (arrays_at slots mem).trans ((r v).2 j hj).symm⟩
  intro j hj
  simp only [Piece.seq,Cursor.join,Forest.merge]
  split
  · exact arrays_at slots (by assumption)
  rename_i out
  have eq : y.next.root j = w.next.root j := by simpa [modified,hj] using out
  cases side : τ.flags (s.base+3) with
  | true => exact (l side).2 j hj
  | false => rw [eq]; exact (r side).2 j hj

theorem Plan.assoc {p w z : Piece} (h : Plan d s i k a b ((p.seq w).seq z)) :
    Plan d s i k a b (p.seq (w.seq z)) := by
  simpa only [Plan,Piece.seq,List.append_assoc] using h

end Makoto.S1.Blend.Actual
