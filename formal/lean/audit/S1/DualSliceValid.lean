import DualSliceRows

/-! Recover safety in execution order using one valuation for all
intermediate values. Conversely prove each row for every valuation
of its actual hypothesis prefix. -/
namespace Makoto.S1.DualSlice
open Projection
open SignedSlice (helper_iff splice_first)
set_option maxHeartbeats 1600000

variable {q : Shape} {ρ : Env}

def probe (n : Nat) (x i j y k l : Int) : Env :=
  { lists := fun _ => List.replicate n 0
    ints := fun r => match r with
      | 1 => x
      | 2 => i
      | 3 => j
      | 4 => y
      | 5 => k
      | 6 => l
      | 7 => i*j
      | 8 | 11 | 13 => x+i*j
      | 9 => k*l
      | 10 | 12 | 14 => y+k*l
      | _ => 0 }

theorem Shape.necessary (bound : q.Bounded) (valid : Valid q.goals) : q.Safe := by
  have c := conditions.mp valid
  refine ⟨(helper_iff (single_bounded bound)).mp c.put,?_⟩
  intro x i j y k l input
  let e := probe q.n x i j y k l
  have size : (e.lists 0).length = q.n := List.length_replicate
  have start : Holds e q.entry := entry_iff.mpr ⟨⟨size,zero_bytes _⟩,input⟩
  have mul := c.mul e start
  have scaled : Holds e q.scaled := scaled_iff.mpr ⟨start,rfl,mul⟩
  have lo := c.low e scaled
  have low : Holds e q.low := low_iff.mpr ⟨scaled,rfl,lo⟩
  have mul' := c.mul' e low
  have ext : Holds e q.extended := extended_iff.mpr ⟨low,rfl,mul'⟩
  have hi := c.high e ext
  have high : Holds e q.high := high_iff.mpr ⟨ext,rfl,hi⟩
  have a := c.first e high
  have first : Holds e q.first := first_iff.mpr ⟨high,rfl,a⟩
  have b := c.second e first
  have both : Holds e q.both := both_iff.mpr ⟨first,rfl,b⟩
  have ord := c.order e both
  have inside := c.inside e both
  have ready : Holds e q.ready := ready_iff.mpr ⟨both,⟨rfl,a⟩,⟨rfl,b⟩,ord,inside⟩
  have pos := c.call e ready
  rw [size] at inside
  refine ⟨mul,lo,mul',hi,a.1,?_,inside⟩
  change ((V2.list_slice _ (x+i*j) (y+k*l)).length : Int) > 0 at pos
  simp [V2.list_slice] at pos
  omega

theorem Shape.ends (ok : q.Safe) (h : Holds ρ q.high) :
    (ρ.lists 0).length = q.n ∧ ρ.ints 8 = ρ.ints 1 + ρ.ints 2 * ρ.ints 3 ∧
    0 ≤ ρ.ints 8 ∧ ρ.ints 8 < ρ.ints 10 ∧ ρ.ints 10 ≤ q.n := by
  obtain ⟨ext,e,_⟩ := high_iff.mp h
  obtain ⟨lo,d,_⟩ := extended_iff.mp ext
  obtain ⟨s,c,_⟩ := low_iff.mp lo
  obtain ⟨entry,b,_⟩ := scaled_iff.mp s
  obtain ⟨⟨size,_⟩,input⟩ := entry_iff.mp entry
  obtain ⟨_,_,_,_,pos,ord,inside⟩ := ok.2 _ _ _ _ _ _ input
  rw [e,d,c,b]
  exact ⟨size,rfl,pos,ord,inside⟩

theorem Shape.checked_ends (ok : q.Safe) (h : Holds ρ q.both) :
    (ρ.lists 0).length = q.n ∧ ρ.ints 11 = ρ.ints 1 + ρ.ints 2 * ρ.ints 3 ∧
    ρ.ints 11 < ρ.ints 12 ∧ ρ.ints 12 ≤ (ρ.lists 0).length := by
  obtain ⟨a,b,_⟩ := both_iff.mp h
  obtain ⟨hi,l,_⟩ := first_iff.mp a
  obtain ⟨size,val,_,ord,inside⟩ := ends ok hi
  rw [b,l,size]
  exact ⟨rfl,val,ord,inside⟩

theorem Shape.writeback (ok : q.Safe) (h : Holds ρ q.write) :
    (ρ.lists 16).length = q.n ∧
    Makoto.Seq.get (ρ.lists 16) (ρ.ints 1 + ρ.ints 2 * ρ.ints 3) = ↑q.expect := by
  obtain ⟨ready,_,_,size,head,write⟩ := write_iff.mp h
  obtain ⟨both,⟨l,lo,_⟩,⟨r,_⟩,ord,inside⟩ := ready_iff.mp ready
  obtain ⟨n,eq,pos,_⟩ := checked_ends ok both
  rw [write,splice_size lo ord inside size,n,← eq,← l,splice_first lo (by omega) inside size,head]
  exact ⟨rfl,rfl⟩

theorem Shape.sufficient (bound : q.Bounded) (ok : q.Safe) : Valid q.goals := by
  apply conditions.mpr
  have entry : ∀ e, Holds e q.entry → args e (Fits q.n) :=
    fun _ h => ok.2 _ _ _ _ _ _ (entry_iff.mp h).2
  have hi : ∀ e, Holds e q.high → Word 64 (e.ints 8) ∧ Word 64 (e.ints 10) := by
    intro e h
    have := ends ok h
    have small := bound.1
    unfold Word
    omega
  have second : ∀ e, Holds e q.low → args e (Fits q.n) :=
    fun _ h => entry _ (scaled_iff.mp (low_iff.mp h).1).1
  refine ⟨(helper_iff (single_bounded bound)).mpr ok.1,?_,fun e h => (entry e h).1,?_,
    fun e h => (second e h).2.2.1,?_,
    fun e h => (hi e h).1,fun e h => (hi e (first_iff.mp h).1).2,
    fun _ h => Int.le_of_lt (checked_ends ok h).2.2.1,fun _ h => (checked_ends ok h).2.2.2,
    ?_,fun _ h => congrArg Int.ofNat (writeback ok h).1,fun _ h => (writeback ok h).2⟩
  · intro e h
    rw [defined,holds_append,holds_cons,holds_cons] at h
    have size : ((e.lists 7).length : Int) = q.n := h.2.2.1
    obtain ⟨_,_,_,_,l,m,r⟩ := entry e h.1
    omega
  · intro e h
    obtain ⟨a,m,_⟩ := scaled_iff.mp h
    rw [m]
    exact (entry e a).2.1
  · intro e h
    obtain ⟨a,m,_⟩ := extended_iff.mp h
    rw [m]
    exact (second e a).2.2.2.1
  intro e h
  obtain ⟨b,⟨l,_,_⟩,⟨r,_⟩,_,inside⟩ := ready_iff.mp h
  have pos := (checked_ends ok b).2.2.1
  simp [part,V2.list_slice]
  omega

theorem Shape.valid_iff (bound : q.Bounded) : Valid q.goals ↔ q.Safe :=
  ⟨necessary bound,sufficient bound⟩

end Makoto.S1.DualSlice
