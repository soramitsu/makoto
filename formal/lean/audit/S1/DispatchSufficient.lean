import DispatchGoals
import GridCuts
import ForestChecks
import MultiModels

/-! Sufficiency uses a bound only when the current prefix holds. In
particular a zero cap prevents every check in the loop body, including
nested entries, even if their own invariants would be too weak. -/
namespace Makoto.S1.Dispatch
open Projection
open Forest (Lengths Cursor Piece)
open Cross (Vars Facts)

variable {q : Shape} {ns js : List Nat} {s : Cursor} {p : Piece} {c : Code}
  {i d m cap : Nat} {vs : Vars} {hs : Facts} {ρ : Env} {b : Bool}

theorem entry_iff : Holds ρ q.entry ↔
    let n := q.sizes.length
    Forest.Arrays ρ q.sizes 0 ∧ Word 64 (ρ.ints n) ∧ Word 8 (ρ.ints (n+1)) ∧
    Word 64 (ρ.ints (n+2)) ∧ ρ.ints n ≤ ↑q.l ∧ ρ.ints (n+2) ≤ ↑q.m := by
  simp only [Shape.entry,holds_append,Forest.arrays_iff,holds_cons,holds_nil,and_true,
    word_iff,Cross.less,E.eval]

theorem Cut.lengths {a : Cut} (pre : Lengths ρ a.ns a.s.root) (h : Holds ρ (a.cut b)) :
    Lengths ρ a.ns a.root := by
  have arr := Grid.cutFacts_iff.mp (holds_append.mp (holds_append.mp h).1).2
  intro j hj
  unfold root
  split
  · exact (arr j (by assumption)).1
  exact pre _ hj

theorem Code.lengths (pre : Lengths ρ ns s.root)
    (h : Holds ρ (c.gen ns i d s).facts) :
    Lengths ρ ns (c.gen ns i d s).next.root := by
  induction c generalizing s d with
  | done => exact pre
  | call g more ih =>
    obtain ⟨here,rest⟩ := holds_append.mp h
    exact ih (Forest.after_lengths pre here) rest
  | loop b v body more _ ih =>
    obtain ⟨here,rest⟩ := holds_append.mp h
    exact ih (Cut.lengths pre here) rest

  | branch r o t y z more left right tail =>
    obtain ⟨_,fork⟩ := holds_append.mp h
    obtain ⟨join,rest⟩ := holds_append.mp fork
    apply tail _ rest
    apply Forest.join_lengths _ _ join
    · exact fun ys => left pre ys
    · exact fun zs => right pre zs

theorem Cut.sub_ok {a : Cut} (h : Holds ρ a.body) :
    (Cross.less (a.r+3) a.cap).eval ρ 0 ∧ (Cross.rank a.r (a.r+3)).eval ρ 0 ∧
    ∃ n : Nat, ρ.ints (a.r+3) = ↑n ∧ n < a.cap :=
  Grid.decrease (holds_append.mp (holds_append.mp h).1).2 (holds_append.mp h).2

theorem load_valid {r o : Nat} (small : ∀ n ∈ ns, n ≤ 65535)
    (root : r < ns.length)
    (bounds : ∀ τ, Holds τ hs → Lengths τ ns s.root ∧
      ∃ k : Nat, τ.ints i = ↑k ∧ k+o < Forest.size ns r) :
    Valid ((load s i r o).emit vs hs) := by
  refine valid_cons.mpr ⟨?_,valid_cons.mpr ⟨?_,valid_nil⟩⟩
  · intro τ h
    obtain ⟨_,k,idx,ok⟩ := bounds τ h
    have le := Forest.array_size_bound small root
    apply (word_iff _ _ _).mpr
    change Word 64 (τ.ints i + ↑o)
    rw [idx,← Int.natCast_add]
    exact Multi.fit (by omega)
  · intro τ h
    obtain ⟨prior,add⟩ := holds_append.mp h
    obtain ⟨len,k,idx,ok⟩ := bounds τ prior
    have eq : τ.ints s.base = τ.ints i + ↑o := (Cross.asNum_iff.mp add).1
    change τ.ints s.base < ↑(τ.lists (s.root r)).length
    rw [eq,idx,len r root]
    omega

def Ready (q : Shape) (s : Cursor) (i m : Nat) (c : Code) (hs : Facts) :=
  ∀ ρ, Holds ρ hs → Holds ρ q.entry ∧ Lengths ρ q.sizes s.root ∧
    (∃ k : Nat, ρ.ints i = ↑k ∧ k ≤ m) ∧ c.Accept q m

theorem Code.sufficient (small : ∀ n ∈ q.sizes, n ≤ 65535)
    (ord : c.Bounded q.sizes.length) (pre : Ready q s i m c hs) :
    Valid ((c.gen q.sizes i d s).emit vs hs) := by
  induction c generalizing i m s d vs hs with
  | done => exact valid_nil
  | call g more ih =>
    refine ArrayCall.valid_append.mpr ⟨Forest.rows_valid small ord.1 ?_,ih ord.2 (m := m) ?_⟩
    · intro τ h
      obtain ⟨_,lens,⟨k,val,le⟩,fit,_⟩ := pre τ h
      exact ⟨lens,k,val,fits_mono fit le⟩
    · intro τ h
      obtain ⟨l,r⟩ := holds_append.mp h
      obtain ⟨e,lens,idx,_,ok⟩ := pre τ l
      exact ⟨e,Forest.after_lengths lens r,idx,ok⟩
  | loop flag v body more left right =>
    let a : Cut := ⟨q.sizes,cuts q.sizes.length body,s,flag,v,d⟩
    let part := body.gen q.sizes (a.r+3) (d+1) a.inside
    refine ArrayCall.valid_append.mpr ⟨?_,right ord.2.2 (m := m) ?_⟩
    · change Valid ((a.block part).emit vs hs)
      simp only [Cut.block,ArrayCall.valid_append,valid_cons,valid_nil,and_true]
      refine ⟨⟨?_,?_,?_,?_⟩,left ord.2.1 (m := v-1) ?_⟩
      · intro τ h
        obtain ⟨prefixH,init⟩ := holds_append.mp h
        obtain ⟨entry,_,_,le,_⟩ := pre τ prefixH
        obtain ⟨_,_,_,_,l,u⟩ := entry_iff.mp entry
        have eq := (Cross.asNum_iff.mp init).1
        change τ.ints s.base = τ.ints (seed flag q.sizes.length (q.sizes.length+2)) at eq
        change τ.ints s.base ≤ ↑v
        cases flag <;> simp only [seed,Bool.false_eq_true,↓reduceIte] at eq le <;> omega
      · intro τ h
        exact (Cut.sub_ok (a := a)
          (holds_append.mp (holds_append.mp h).1).2).1
      · intro τ h
        exact (Cut.sub_ok (a := a)
          (holds_append.mp (holds_append.mp (holds_append.mp h).1).1).2).2.1
      · intro τ h
        exact Grid.dec_word (holds_append.mp (holds_append.mp h).2).2
      · intro τ h
        obtain ⟨prior,inside⟩ := holds_append.mp h
        obtain ⟨entry,len,_,_,ok,_⟩ := pre τ prior
        obtain ⟨_,_,k,val,lt⟩ := Cut.sub_ok (a := a) inside
        change k < v at lt
        exact ⟨entry,Cut.lengths (a := a) len (holds_append.mp inside).1,
          ⟨k,val,by omega⟩,ok (by omega)⟩
    · intro τ h
      obtain ⟨prior,cut⟩ := holds_append.mp h
      obtain ⟨entry,len,idx,_,_,ok⟩ := pre τ prior
      exact ⟨entry,Cut.lengths (a := a) len cut,idx,ok⟩

  | branch r o t y z more left right next =>
    obtain ⟨root,_,_,_,byes,bno,bmore⟩ := ord
    rw [gen]
    refine ArrayCall.valid_append.mpr ⟨load_valid small root ?_,ArrayCall.valid_append.mpr
      ⟨ArrayCall.valid_append.mpr ⟨left byes (m := m) ?_,right bno (m := m) ?_⟩,
        next bmore (m := m) ?_⟩⟩
    · intro τ h
      obtain ⟨_,len,⟨k,idx,le⟩,hi,_⟩ := pre τ h
      exact ⟨len,k,idx,by omega⟩
    · intro τ h
      obtain ⟨entry,len,idx,_,ok,_⟩ := pre τ (holds_append.mp (holds_append.mp h).1).1
      exact ⟨entry,len,idx,ok⟩
    · intro τ h
      obtain ⟨entry,len,idx,_,_,ok,_⟩ := pre τ (holds_append.mp (holds_append.mp h).1).1
      exact ⟨entry,len,idx,ok⟩
    · intro τ h
      obtain ⟨prior,join⟩ := holds_append.mp h
      obtain ⟨entry,len,idx,_,_,_,ok⟩ := pre τ (holds_append.mp prior).1
      refine ⟨entry,Forest.join_lengths ?_ ?_ join,idx,ok⟩
      · exact fun ys => Code.lengths len ys
      · exact fun zs => Code.lengths len zs

theorem first_ready (safe : q.Safe) :
    Ready q (startCursor q.sizes.length) q.sizes.length q.l q.code q.entry := by
  intro τ h
  obtain ⟨arr,⟨lo,_⟩,_,_,hi,_⟩ := entry_iff.mp h
  refine ⟨h,?_,⟨(τ.ints q.sizes.length).toNat,by omega,by omega⟩,safe⟩
  intro j hj
  simpa only [Nat.zero_add] using (arr j hj).1

end Makoto.S1.Dispatch
