import SignedScaleRows

/-! A valid row sees the exact signed cut state. To recover necessity
we extend that state with the results of successful earlier operations.
In particular, no hypothesis that a product fits is used to prove the
product obligation itself. -/
namespace Makoto.S1.SignedScale
open Bridge (Env Term Holds Fits Valid)

variable {ρ : Env} {q : Shape} {n f y : Int}

theorem Shape.at_cut (safe : q.Safe) (h : Holds (q.cut true) ρ) :
    q.Step (ρ 5) (ρ 1) (ρ 6) := by
  obtain ⟨entry,_,out,inv,tag,take⟩ := cut_iff.mp h
  have factor := (entry_iff.mp entry).2.2.2.1.2.2.1
  apply safe.advance _ _ _ factor inv out
  split at tag
  · assumption
  simp at take
  omega

theorem Shape.sufficient (bound : q.Bounded) (safe : q.Safe) : Valid q.goals := by
  apply conditions.mpr
  constructor
  · intro τ _ h
    obtain ⟨_,_,_,pre,⟨a,_⟩,b,_⟩ := entry_iff.mp h
    rw [inv_iff,a,b]
    exact (input_bounds bound pre).2.2.2
  · intro τ _ h
    obtain ⟨a,⟨d,_⟩,e,_⟩ := body_iff.mp h
    obtain ⟨p,⟨x,_⟩,z,_⟩ := added_iff.mp a
    obtain ⟨cut,r,_⟩ := scaled_iff.mp p
    rw [inv_iff,e,d,z,x,r]
    exact (at_cut safe cut).2.2.2
  · intro τ _ h
    obtain ⟨_,⟨d,_⟩,e,_⟩ := body_iff.mp (append.mp h).1
    have := (inv_iff.mp (append.mp h).2).1
    rw [one]
    simp [rank,Term.holds,Term.val]
    omega
  · intro τ _ h
    rw [one,word_iff]
    exact (at_cut safe h).1
  · intro τ _ h
    obtain ⟨cut,prod,_⟩ := scaled_iff.mp h
    rw [one,word_iff]
    change Word (τ 8 + τ 6)
    rw [prod]
    exact (at_cut safe cut).2.1
  · intro τ _ h
    rw [one,word_iff]
    exact (at_cut safe (scaled_iff.mp (added_iff.mp h).1).1).2.2.1
  intro τ _ h
  obtain ⟨_,_,w,inv,flag,off⟩ := cut_iff.mp h
  apply exit_iff.mpr
  apply safe.finish _ _ w
  have lo := inv.1
  have zero : τ 5 = 0 := by split at flag <;> simp at off <;> omega
  rwa [zero] at inv

def probe (q : Shape) (n f y : Int) : Env
  | 1 => f
  | 2 | 4 => q.base
  | 5 => n
  | 6 => y
  | 7 => if 0 < n then 1 else 0
  | 8 => n*f
  | 9 | 10 => n*f+y
  | 11 | 12 => n-1
  | _ => 0

theorem probe_cut (bound : q.Bounded) (factor : q.Factor f) (inv : q.Inv n y)
    (small : Word y) :
    Holds (q.cut (decide (0 < n))) (probe q n f y) := by
  have pre : q.Input 0 f q.base := ⟨Int.le_refl _,bound.1,factor,Int.le_refl _,bound.2.2.2.2.2.1⟩
  obtain ⟨zero,fits,base,_⟩ := Shape.input_bounds bound pre
  have cap := bound.2.1
  have low := inv.1
  have high := inv.2.1
  have count : Word n := by unfold Word at *; omega
  rw [cut_iff,entry_iff]
  refine ⟨⟨zero,fits,base,pre,⟨rfl,zero⟩,rfl,base⟩,count,small,inv,rfl,?_⟩
  simp [probe]

theorem Shape.necessary (bound : q.Bounded) (valid : Valid q.goals) : q.Safe := by
  have rows := conditions.mp valid
  constructor
  · intro n f y factor inv small pos
    let τ := probe q n f y
    have hit : τ 7 = 1 := if_pos pos
    have cut := probe_cut bound factor inv small
    rw [decide_eq_true pos] at cut
    have mul : Word (n*f) := word_iff.mp (one.mp (rows.mul τ ⟨.inr hit,trivial⟩ cut))
    have scaled : Holds q.scaled τ := scaled_iff.mpr ⟨cut,rfl,mul⟩
    have add : Word (n*f+y) := word_iff.mp (one.mp (rows.add τ ⟨.inr hit,trivial⟩ scaled))
    have added : Holds q.added τ := added_iff.mpr ⟨scaled,⟨rfl,add⟩,rfl,add⟩
    have sub : Word (n-1) := word_iff.mp (one.mp (rows.sub τ ⟨.inr hit,trivial⟩ added))
    have body : Holds q.body τ := body_iff.mpr ⟨added,⟨rfl,sub⟩,rfl,sub⟩
    exact ⟨mul,add,sub,inv_iff.mp (rows.preserve τ ⟨.inr hit,trivial⟩ body)⟩
  intro y inv small
  have factor : q.Factor q.low := ⟨Int.le_refl _,bound.2.2.1⟩
  exact exit_iff.mp (rows.post _ ⟨.inl rfl,trivial⟩ (probe_cut bound factor inv small))

theorem Shape.valid_iff (bound : q.Bounded) : Valid q.goals ↔ q.Safe :=
  ⟨necessary bound,sufficient bound⟩

end Makoto.S1.SignedScale
