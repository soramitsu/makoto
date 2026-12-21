import InterleaveGoals
import GridCuts
import ForestChecks
import MultiModels

/-! Sufficiency uses a bound only when the current prefix holds. In
particular a zero cap prevents every check in the loop body, including
nested entries, even if their own invariants would be too weak. -/
namespace Makoto.S1.Interleave
open Projection
open Forest (Lengths Cursor Piece)
open Cross (Vars Facts)

variable {q : Shape} {ns js : List Nat} {s : Cursor} {p : Piece} {c : Code}
  {i d m cap : Nat} {vs : Vars} {hs : Facts} {ρ : Env} {b : Bool}

theorem entry_iff : Holds ρ q.entry ↔
    let n := q.sizes.length
    Forest.Arrays ρ q.sizes 0 ∧ Word 64 (ρ.ints n) ∧ Word 8 (ρ.ints (n+1)) ∧
    Word 64 (ρ.ints (n+2)) ∧ Word 64 (ρ.ints (n+3)) ∧
    ρ.ints n ≤ ↑q.l ∧ ρ.ints (n+2) ≤ ↑q.m ∧ ρ.ints (n+3) ≤ ↑q.maxScale := by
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
  | loop b v _ body more _ ih =>
    obtain ⟨here,rest⟩ := holds_append.mp h
    exact ih (Cut.lengths pre here) rest

theorem Cut.sub_ok {a : Cut} (h : Holds ρ a.sub) :
    (Cross.less (a.r+3) a.cap).eval ρ 0 ∧ (Cross.rank a.r (a.r+3)).eval ρ 0 ∧
    ∃ n : Nat, ρ.ints (a.r+3) = ↑n ∧ n < a.cap :=
  Grid.decrease (holds_append.mp (holds_append.mp h).1).2 (holds_append.mp h).2

theorem Cut.product_ok (a : Cut) (eq : a.ns = q.sizes) (entry : Holds ρ q.entry)
    (step : Holds ρ a.sub) :
    0 < a.cap ∧ ∃ k : Nat, a.product.eval ρ 0 = ↑k ∧ k ≤ (a.cap-1)*q.maxScale := by
  obtain ⟨_,_,_,_,⟨lo,_⟩,_,_,hi⟩ := entry_iff.mp entry
  obtain ⟨_,_,n,idx,lt⟩ := sub_ok step
  let f := ρ.ints (q.sizes.length+3)
  refine ⟨by omega,n*f.toNat,?_,Nat.mul_le_mul (by omega) (by unfold f; omega)⟩
  change ρ.ints (a.r+3) * ρ.ints (a.ns.length+3) = _
  rw [idx,eq,Int.natCast_mul,Int.toNat_of_nonneg lo]

theorem Cut.extra_iff {a : Cut} : Valid (a.extra vs hs) ↔
    (a.acc = true → ∀ τ, Holds τ (hs ++ a.scaled) → (word 64 a.sum).eval τ 0) := by
  cases h : a.acc <;> simp [extra,h,valid_cons,valid_nil,Row.valid,row]

theorem Cut.body_scaled {a : Cut} (h : Holds ρ a.body) : Holds ρ a.scaled := by
  unfold body at h
  split at h
  · exact (holds_append.mp h).1
  exact h

theorem Cut.key_eq {a : Cut} (h : Holds ρ a.body) {k x : Nat}
    (parent : ρ.ints a.parent = ↑k) (product : ρ.ints (a.r+4) = ↑x) :
    ρ.ints a.key = ↑(indexOf a.acc k x) := by
  unfold body at h
  cases eq : a.acc
  · rw [key,eq]; exact product
  rw [eq,if_pos rfl] at h
  have sum := (Cross.asNum_iff.mp (holds_append.mp h).2).1
  change ρ.ints (a.r+5) = ρ.ints a.parent + ρ.ints (a.r+4) at sum
  rw [parent,product,← Int.natCast_add] at sum
  rw [key,eq]
  exact sum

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
  | loop flag v acc body more left right =>
    let a : Cut := ⟨q.sizes,cuts q.sizes.length body,s,flag,v,d,i,acc⟩
    let part := body.gen q.sizes a.key (d+1) a.inside
    refine ArrayCall.valid_append.mpr ⟨?_,right ord.2.2 (m := m) ?_⟩
    · change Valid ((a.block part).emit vs hs)
      simp only [Cut.block,ArrayCall.valid_append,valid_cons,valid_nil,and_true]
      refine ⟨⟨⟨?_,?_,?_,?_,?_⟩,Cut.extra_iff.mpr ?_⟩,
        left ord.2.1 (m := indexOf acc m ((v-1)*q.maxScale)) ?_⟩
      · intro τ h
        obtain ⟨prefixH,init⟩ := holds_append.mp h
        obtain ⟨entry,_,_,le,_⟩ := pre τ prefixH
        obtain ⟨_,_,_,_,_,l,u,_⟩ := entry_iff.mp entry
        have eq := (Cross.asNum_iff.mp init).1
        change τ.ints s.base = τ.ints (seed flag q.sizes.length (q.sizes.length+2)) at eq
        change τ.ints s.base ≤ ↑v
        cases flag <;> simp only [seed,Bool.false_eq_true,↓reduceIte] at eq le <;> omega
      · intro τ h
        exact (Cut.sub_ok (a := a)
          (holds_append.mp (Cut.body_scaled (a := a) (holds_append.mp (holds_append.mp h).1).2)).1).1
      · intro τ h
        exact (Cut.sub_ok (a := a)
          (holds_append.mp (Cut.body_scaled (a := a) (holds_append.mp (holds_append.mp (holds_append.mp h).1).1).2)).1).2.1
      · intro τ h
        exact Grid.dec_word (holds_append.mp (holds_append.mp h).2).2
      · intro τ h
        obtain ⟨prior,step⟩ := holds_append.mp h
        obtain ⟨entry,_,_,_,ok,_⟩ := pre τ prior
        obtain ⟨pos,k,val,le⟩ := a.product_ok rfl entry step
        change (word 64 a.product).eval τ 0
        rw [word_iff,val]
        exact Multi.fit (Nat.lt_of_le_of_lt (Nat.le_trans le (product_le acc m _)) (ok pos).1)
      · intro add τ h
        obtain ⟨prior,scaled⟩ := holds_append.mp h
        obtain ⟨entry,_,⟨k,parent,le⟩,_,ok,_⟩ := pre τ prior
        obtain ⟨step,scale⟩ := holds_append.mp scaled
        obtain ⟨pos,x,val,hx⟩ := a.product_ok rfl entry step
        have idx := (Cross.asNum_iff.mp scale).1.trans val
        rw [word_iff]
        change Word 64 (τ.ints i + τ.ints (a.r+4))
        rw [parent,idx,← Int.natCast_add]
        have fit := (ok pos).1
        change acc = true at add
        rw [indexOf,if_pos add] at fit
        exact Multi.fit (Nat.lt_of_le_of_lt (Nat.add_le_add le hx) fit)
      · intro τ h
        obtain ⟨prior,inside⟩ := holds_append.mp h
        obtain ⟨entry,len,⟨k,parent,le⟩,_,ok,_⟩ := pre τ prior
        obtain ⟨step,scale⟩ := holds_append.mp (Cut.body_scaled (a := a) inside)
        obtain ⟨pos,x,val,hx⟩ := a.product_ok rfl entry step
        exact ⟨entry,Cut.lengths (a := a) len (holds_append.mp step).1,
          ⟨_,Cut.key_eq (a := a) inside parent ((Cross.asNum_iff.mp scale).1.trans val),
            index_mono acc le hx⟩,(ok pos).2⟩
    · intro τ h
      obtain ⟨prior,cut⟩ := holds_append.mp h
      obtain ⟨entry,len,idx,_,_,ok⟩ := pre τ prior
      exact ⟨entry,Cut.lengths (a := a) len cut,idx,ok⟩

theorem first_ready (safe : q.Safe) :
    Ready q (startCursor q.sizes.length) q.sizes.length q.l q.code q.entry := by
  intro τ h
  obtain ⟨arr,⟨lo,_⟩,_,_,_,hi,_⟩ := entry_iff.mp h
  refine ⟨h,?_,⟨(τ.ints q.sizes.length).toNat,by omega,by omega⟩,safe⟩
  intro j hj
  simpa only [Nat.zero_add] using (arr j hj).1

end Makoto.S1.Interleave
