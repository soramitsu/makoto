import GridSyntax

/-! A rectangle of loop cuts is checked without enumerating either
counter. Opposite corners catch a lower endpoint overtaking an
independent upper endpoint. Together they bound both additions. -/
namespace Makoto.S1.Grid

variable {ns : List Nat} {n k v w : Nat}

theorem Arg.interior {a : Arg} (hn : n ≤ v) (hk : k ≤ w)
    (x : a.Fits ns v 0) (y : a.Fits ns 0 w) :
    a.Fits ns n k := by
  cases hl : a.lo.inner <;> cases hh : a.hi.inner <;>
    simp [Fits,Index.atPoint,Index.base,hl,hh] at x y ⊢ <;> omega

theorem Call.interior {g : Call} (hn : n ≤ v) (hk : k ≤ w)
    (x : g.Fits ns v 0) (y : g.Fits ns 0 w) :
    g.Fits ns n k :=
  ⟨Arg.interior hn hk x.1 y.1,Arg.interior hn hk x.2.1 y.2.1,
    Arg.interior hn hk x.2.2 y.2.2⟩

theorem Shape.interior {q : Shape} (hn : n ≤ v) (hk : k ≤ w)
    (x : q.Fits v 0) (y : q.Fits 0 w) : q.Fits n k := by
  refine ⟨?_,fun pos => Call.interior hn hk (x.2.1 pos) (y.2.1 pos),
    Call.interior hn hk x.2.2 y.2.2⟩
  have a := x.1
  have b := y.1
  cases hi : q.index.inner <;> simp [Index.atPoint,Index.base,hi] at a b ⊢ <;> omega

def Shape.intervalOK (q : Shape) : Bool :=
  decide (q.l ≤ q.v ∧ (0 < q.v → q.m ≤ q.w) ∧
    (0 < q.v → 0 < q.w →
      q.Fits (q.v-1) 0 ∧ q.Fits 0 (q.w-1)))

theorem Shape.safe_iff (q : Shape) : q.Safe ↔ q.intervalOK = true := by
  rw [intervalOK,decide_eq_true_eq]
  constructor
  · rintro ⟨o,i,body⟩
    exact ⟨o,i,fun hv hw => ⟨body _ (by omega) 0 hw,body 0 hv _ (by omega)⟩⟩
  · rintro ⟨o,i,corners⟩
    refine ⟨o,i,?_⟩
    intro n hn k hk
    obtain ⟨x,y⟩ := corners (by omega) (by omega)
    exact interior (by omega) (by omega) x y

theorem Shape.interval_iff (q : Shape) :
    (q.Safe ∧ q.PostsOK) ↔ (q.intervalOK && decide q.PostsOK) = true := by
  simp [safe_iff]

namespace Controls

private def call : Call :=
  ⟨⟨0,⟨false,0⟩,⟨true,2⟩⟩,⟨1,⟨true,0⟩,⟨false,2⟩⟩,⟨2,⟨true,0⟩,⟨true,1⟩⟩⟩

private def sample (v w : Nat) : Shape :=
  ⟨[5,5,5],0,0,v,w,0,⟨true,0⟩,1,call,call,[]⟩

theorem corners :
    (sample 2 2).Safe ∧ (sample 3 3).Fits 2 2 ∧
    ¬ (sample 3 2).Safe ∧ ¬ (sample 2 3).Safe ∧
    ({sample 0 0 with m := 2^64-1} : Shape).Safe ∧ (sample (2^64-1) 0).Safe ∧
    ¬ ({sample 1 0 with m := 1} : Shape).Safe := by
  simp only [Shape.safe_iff]
  decide +kernel

end Controls
end Makoto.S1.Grid
