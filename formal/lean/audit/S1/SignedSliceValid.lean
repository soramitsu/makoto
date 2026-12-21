import SignedSliceRows

/-! Necessary and sufficient conditions for the entire ordered family.
A counterexample valuation of the caller is extended with each checked
result in turn. None of the arithmetic obligations assumes its own fit. -/
namespace Makoto.S1.SignedSlice
open Projection
set_option maxHeartbeats 2200000

variable {q : Shape} {ρ : Env} {x i j d : Int}

theorem helper_iff (bound : q.Bounded) : Valid q.helper ↔ q.value = q.expect := by
  simp only [Shape.helper,spec,row,putFacts,boundRead,valid_cons,valid_nil,Row.valid,holds_append,
    holds_cons,holds_nil,slice_iff,word_iff,E.eval,Makoto.Seq.len,and_true]
  constructor
  · rintro ⟨_,_,post⟩
    let e : Env := { lists := fun k => if k = 2 then [↑q.value] else [0] }
    have v := bound.2.1
    have ok : Slice [↑q.value] :=
      ⟨by simp [Word],singleton_byte (by unfold Word; omega)⟩
    have start : Slice [0] := ⟨by simp [Word],zero_bytes 1⟩
    exact Int.ofNat_inj.mp (post e ⟨⟨start,by simp [e]⟩,rfl,by simp [e,Word],
      by simp [e],rfl,ok⟩)
  intro same
  refine ⟨?_,fun _ h => h.2,?_⟩
  · rintro e ⟨⟨_,a⟩,_,b⟩
    rw [b]
    exact ⟨Int.le_refl _,a⟩
  rintro e ⟨⟨_,nonempty⟩,zero,_,_,write,_⟩
  rw [write,zero,same]
  cases h : e.lists 0 with
  | nil => rw [h] at nonempty; simp at nonempty
  | cons => rfl

def probe (n : Nat) (x i j d : Int) : Env :=
  { lists := fun _ => List.replicate n 0
    ints := fun r => match r with
      | 1 => x
      | 2 => i
      | 3 => j
      | 4 => d
      | 5 => i*j
      | 6 | 8 | 10 => x+i*j
      | 7 | 9 | 11 => x+i*j+d
      | _ => 0 }

theorem Shape.necessary (bound : q.Bounded) (valid : Valid q.goals) : q.Safe := by
  have c := conditions.mp valid
  refine ⟨(helper_iff bound).mp c.put,?_⟩
  intro x i j d input
  let e := probe q.n x i j d
  have size : (e.lists 0).length = q.n := List.length_replicate
  have start : Holds e q.entry := entry_iff.mpr ⟨⟨size,zero_bytes _⟩,input⟩
  have mul := c.mul e start
  have scaled : Holds e q.scaled := scaled_iff.mpr ⟨start,rfl,mul⟩
  have lo := c.low e scaled
  have low : Holds e q.low := low_iff.mpr ⟨scaled,rfl,lo⟩
  have hi := c.high e low
  have high : Holds e q.high := high_iff.mpr ⟨low,rfl,hi⟩
  have a := c.first e high
  have first : Holds e q.first := first_iff.mpr ⟨high,rfl,a⟩
  have b := c.second e first
  have both : Holds e q.both := both_iff.mpr ⟨first,rfl,b⟩
  have ord := c.order e both
  have inside := c.inside e both
  have ready : Holds e q.ready := ready_iff.mpr ⟨both,⟨rfl,a⟩,⟨rfl,b⟩,ord,inside⟩
  have pos := c.call e ready
  rw [size] at inside
  refine ⟨mul,lo,hi,a.1,?_,inside⟩
  change ((V2.list_slice _ (x+i*j) (x+i*j+d)).length : Int) > 0 at pos
  simp [V2.list_slice] at pos
  omega

theorem splice_first {xs ys : List Int} {a b : Int} (lo : 0 ≤ a) (ord : a < b)
    (hi : b ≤ xs.length) (size : (ys.length : Int) = b - a) :
    Makoto.Seq.get (V2.list_splice xs a b ys) a = Makoto.Seq.get ys 0 := by
  have first : (xs.take a.toNat).length = a.toNat := List.length_take_of_le (by omega)
  have both : (xs.take a.toNat ++ ys).length = b.toNat := by
    rw [List.length_append,first]
    omega
  simp only [Makoto.Seq.get,if_pos lo,if_pos (Int.le_refl 0),List.getD_eq_getElem?_getD,
    V2.list_splice]
  rw [List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),first,
    Nat.sub_self]
  rfl

theorem Shape.checked_ends (ok : q.Safe) (h : Holds ρ q.both) :
    (ρ.lists 0).length = q.n ∧ ρ.ints 8 = ρ.ints 1 + ρ.ints 2 * ρ.ints 3 ∧
    ρ.ints 8 < ρ.ints 9 ∧ ρ.ints 9 ≤ (ρ.lists 0).length := by
  obtain ⟨a,b,_⟩ := both_iff.mp h
  obtain ⟨hi,l,_⟩ := first_iff.mp a
  obtain ⟨lo,y,_⟩ := high_iff.mp hi
  obtain ⟨s,z,_⟩ := low_iff.mp lo
  obtain ⟨entry,w,_⟩ := scaled_iff.mp s
  obtain ⟨⟨size,_⟩,input⟩ := entry_iff.mp entry
  obtain ⟨_,_,_,_,ord,inside⟩ := ok.2 _ _ _ _ input
  rw [b,l,y,z,w,size]
  exact ⟨rfl,rfl,ord,inside⟩

theorem Shape.writeback (ok : q.Safe) (h : Holds ρ q.write) :
    (ρ.lists 13).length = q.n ∧
    Makoto.Seq.get (ρ.lists 13) (ρ.ints 1 + ρ.ints 2 * ρ.ints 3) = ↑q.expect := by
  obtain ⟨ready,_,_,size,head,write⟩ := write_iff.mp h
  obtain ⟨both,⟨l,lo,_⟩,⟨r,_⟩,ord,inside⟩ := ready_iff.mp ready
  obtain ⟨n,eq,pos,_⟩ := checked_ends ok both
  rw [write,splice_size lo ord inside size,n,← eq,← l,splice_first lo (by omega) inside size,head]
  exact ⟨rfl,rfl⟩

theorem Shape.sufficient (bound : q.Bounded) (ok : q.Safe) : Valid q.goals := by
  apply conditions.mpr
  have entry : ∀ e, Holds e q.entry →
      Fits q.n (e.ints 1) (e.ints 2) (e.ints 3) (e.ints 4) :=
    fun _ h => ok.2 _ _ _ _ (entry_iff.mp h).2
  have hi : ∀ e, Holds e q.high → Word 64 (e.ints 6) ∧ Word 64 (e.ints 7) := by
    intro e h
    obtain ⟨lo,b,_⟩ := high_iff.mp h
    obtain ⟨s,a,_⟩ := low_iff.mp lo
    obtain ⟨init,m,_⟩ := scaled_iff.mp s
    have fit := entry e init
    have small := bound.1
    unfold Fits Word at *
    omega
  refine ⟨(helper_iff bound).mpr ok.1,?_,fun e h => (entry e h).1,?_,?_,
    fun e h => (hi e h).1,fun e h => (hi e (first_iff.mp h).1).2,
    fun _ h => Int.le_of_lt (checked_ends ok h).2.2.1,fun _ h => (checked_ends ok h).2.2.2,
    ?_,fun _ h => congrArg Int.ofNat (writeback ok h).1,fun _ h => (writeback ok h).2⟩
  · intro e h
    rw [defined,holds_append,holds_cons,holds_cons] at h
    have size : ((e.lists 5).length : Int) = q.n := h.2.2.1
    obtain ⟨_,_,_,l,m,r⟩ := entry e h.1
    omega
  · intro e h
    obtain ⟨a,m,_⟩ := scaled_iff.mp h
    rw [m]
    exact (entry e a).2.1
  · intro e h
    obtain ⟨s,a,_⟩ := low_iff.mp h
    obtain ⟨start,m,_⟩ := scaled_iff.mp s
    rw [a,m]
    exact (entry e start).2.2.1
  intro e h
  obtain ⟨b,⟨l,lo,_⟩,⟨r,_⟩,_,inside⟩ := ready_iff.mp h
  have pos := (checked_ends ok b).2.2.1
  simp [part,V2.list_slice]
  omega

theorem Shape.valid_iff (bound : q.Bounded) : Valid q.goals ↔ q.Safe :=
  ⟨necessary bound,sufficient bound⟩

end Makoto.S1.SignedSlice
