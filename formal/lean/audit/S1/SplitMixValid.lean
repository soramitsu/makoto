import SplitMixSafe

/-! To force the size inequalities use the largest two counter values
and the high endpoints of the upper inputs. For strict order choose
the lower input high and the upper input low. Both assignments satisfy
the counter cuts. Each cast and addition must be proved before its
result can be used to discharge the next premise. -/
namespace Makoto.S1.SplitMix
open Projection
open Cross (asNum_iff required_iff)
open SignedSlice (Bounds)
set_option maxHeartbeats 1500000

variable {q : Shape} {p : Values} {ρ : Env} {i r u t site : Nat} {hs : Cross.Facts}

def probe (q : Shape) (p : Values) : Env :=
  let n : Int := (q.u : Int) - 1
  let m : Int := (q.v : Int) - 1
  let k := n+m
  { lists := fun x => List.replicate (match x with
      | 0 | 19 | 26 => q.n0
      | 1 => q.n1
      | _ => q.n2) 0
    flags := fun _ => true
    options := fun _ => some 0
    ints := fun x => match x with
      | 3 | 18 | 21 => q.u
      | 5 | 25 | 28 => q.v
      | 6 | 12 => p.a
      | 7 | 13 => p.b
      | 8 | 14 => p.d
      | 9 | 15 => p.e
      | 10 | 16 => p.f
      | 11 | 17 => p.g
      | 23 | 24 => n
      | 30 | 31 => m
      | 32 => k
      | 36 | 38 => k+p.a
      | 37 | 39 => k+p.b
      | 40 | 42 => k+p.d
      | 41 | 43 => k+p.e
      | 44 | 46 => k+p.f
      | 45 | 47 => k+p.g
      | _ => 0 }

private theorem plain (n : Nat) : Projection.Array n (List.replicate n 0) :=
  ⟨List.length_replicate,zero_bytes _⟩

private theorem fit {n : Nat} (h : n < 2^64) : Word 64 n := by unfold Word; omega

theorem probe_casts (b : q.Bounded) (input : q.Input p) (ok : Valid q.conversions) :
    Holds (probe q p) (q.casts 6) := by
  apply realize_casts ok
  · exact ⟨plain _,plain _,plain _,fit b.2.2.2.1,by change Word 8 0; unfold Word; decide,
      fit b.2.2.2.2.1,Int.le_refl _,Int.le_refl _,input⟩
  intro k lt
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem probe_body (b : q.Bounded) (input : q.Input p) (ok : Valid q.conversions)
    (ou : 0 < q.u) (iv : 0 < q.v) : Holds (probe q p) q.body := by
  have a := b.2.2.2.1
  have d := b.2.2.2.2.1
  have an : Word 64 ((q.u : Int)-1) := by unfold Word; omega
  have dm : Word 64 ((q.v : Int)-1) := by unfold Word; omega
  have outer : Holds (probe q p) q.outer := by
    refine holds_append.mpr ⟨holds_append.mpr ⟨holds_append.mpr
      ⟨probe_casts b input ok,asNum_iff.mpr ⟨rfl,fit a⟩⟩,?_⟩,
      Grid.counter_iff.mpr ⟨fit a,Int.le_refl _,?_,rfl⟩⟩
    · simp only [holds_cons,holds_nil,Cross.array_ok]
      exact ⟨plain _,plain _,True.intro⟩
    exact (decide_eq_true (show (q.u : Int) > 0 by omega)).symm
  have middle : Holds (probe q p) q.middle :=
    holds_append.mpr ⟨holds_append.mpr ⟨outer,Grid.down_iff.mpr ⟨⟨rfl,an⟩,rfl,an⟩⟩,
      asNum_iff.mpr ⟨rfl,fit d⟩⟩
  refine holds_append.mpr ⟨holds_append.mpr ⟨holds_append.mpr ⟨middle,?_⟩,
    Grid.counter_iff.mpr ⟨fit d,Int.le_refl _,?_,rfl⟩⟩,
    Grid.down_iff.mpr ⟨⟨rfl,dm⟩,rfl,dm⟩⟩
  · simp only [holds_cons,holds_nil,Cross.array_ok]
    exact ⟨plain _,plain _,True.intro⟩
  exact (decide_eq_true (show (q.v : Int) > 0 by omega)).symm

theorem bind_arg (valid : Valid (argRows r u i t site hs)) (pre : Holds ρ hs)
    (l : ρ.ints u = ρ.ints 32 + ρ.ints i) (h : ρ.ints (u+1) = ρ.ints 32 + ρ.ints (i+1))
    (a : ρ.ints (u+2) = ρ.ints u) (b : ρ.ints (u+3) = ρ.ints (u+1)) :
    Holds ρ (argFacts r u i) := by
  simp only [argRows,valid_cons,valid_nil,and_true,Row.valid,row,word_iff,endpoint,E.eval,
    holds_append,asNum_iff,Makoto.Seq.len] at valid
  obtain ⟨first,second,ord,inside⟩ := valid
  have one := And.intro pre (And.intro l (l.symm ▸ first ρ pre : Word 64 (ρ.ints u)))
  have two := And.intro one (And.intro h (h.symm ▸ second ρ one : Word 64 (ρ.ints (u+1))))
  exact arg_iff.mpr ⟨⟨one.2,two.2⟩,⟨a,a.symm ▸ one.2.2⟩,⟨b,b.symm ▸ two.2.2⟩,
    by rw [a,b]; exact ord ρ two,by rw [b]; exact inside ρ two⟩


theorem arg_necessary (facts : Holds ρ (argFacts r u i))
    (pre : (Cross.required r (u+2)).eval ρ 0) :
    ρ.ints i < ρ.ints (i+1) ∧ ρ.ints 32 + ρ.ints (i+1) ≤ (ρ.lists r).length := by
  have h := arg_iff.mp facts
  have ord := (required_iff h.2.1.2.1 h.2.2.2.2).mp pre
  change ρ.ints (u+2) < ρ.ints (u+3) at ord
  omega

theorem max_rows (b : q.Bounded) (valid : Valid q.goals) (input : q.Input p)
    (ou : 0 < q.u) (iv : 0 < q.v) :
    let k : Int := ↑((q.u-1)+(q.v-1))
    (p.a < p.b ∧ k+p.b ≤ q.n0) ∧ (p.d < p.e ∧ k+p.e ≤ q.n1) ∧
      p.f < p.g ∧ k+p.g ≤ q.n2 := by
  simp only [Shape.goals,ArrayCall.valid_append,valid_cons,valid_nil,and_true] at valid
  obtain ⟨⟨⟨⟨⟨⟨⟨_,casts⟩,_⟩,add⟩,one⟩,two⟩,three⟩,pre⟩ := valid
  let e := probe q p
  have body := probe_body b input casts ou iv
  have sum_ok := (word_iff e 64 sum).mp (add e body)
  have grant : Holds e q.granted := by
    refine holds_append.mpr ⟨holds_append.mpr ⟨body,asNum_iff.mpr ⟨rfl,sum_ok⟩⟩,?_⟩
    simp [cursor,Forest.Cursor.grant,Forest.Cursor.alloc,Cross.unpack,Cross.someTest,
      holds_cons,holds_nil,word,E.eval,e,probe]
  have a := bind_arg one grant rfl rfl rfl rfl
  have first := holds_append.mpr ⟨grant,a⟩
  have d := bind_arg two first rfl rfl rfl rfl
  have second := holds_append.mpr ⟨first,d⟩
  have f := bind_arg three second rfl rfl rfl rfl
  have ready : Holds e q.ready := holds_append.mpr ⟨second,f⟩
  simp only [Shape.preconditions,valid_cons,valid_nil,and_true] at pre
  have x := arg_necessary a (pre.1 e ready)
  have y := arg_necessary d (pre.2.1 e ready)
  have z := arg_necessary f (pre.2.2 e ready)
  simp only [e,probe,List.length_replicate,Nat.reduceAdd] at x y z
  dsimp only
  omega

private theorem low {b : Bounds} (h : b.Ordered) : b.Has b.lo :=
  ⟨h.1,Int.le_refl _,h.2.2⟩

private theorem high {b : Bounds} (h : b.Ordered) : b.Has b.hi :=
  ⟨h.2.1,h.2.2,Int.le_refl _⟩

theorem Shape.necessary (b : q.Bounded) (valid : Valid q.goals) : q.Safe := by
  obtain ⟨a,c,d,e,f,g⟩ := b.2.2.2.2.2
  have all : q.Input ⟨q.a.lo,q.b.lo,q.d.lo,q.e.lo,q.f.lo,q.g.lo⟩ :=
    ⟨low a,low c,low d,low e,low f,low g⟩
  have conversion : Valid q.conversions := by
    simp only [goals,ArrayCall.valid_append] at valid
    exact valid.1.1.1.1.1.1.2
  have cast := (casts_iff.mp (probe_casts b all conversion)).2
  refine ⟨(cast 0 (by decide)).2.1,(cast 1 (by decide)).2.1,(cast 2 (by decide)).2.1,
    (cast 3 (by decide)).2.1,(cast 4 (by decide)).2.1,(cast 5 (by decide)).2.1,?_⟩
  intro ou iv
  have sep : q.Input ⟨q.a.hi,q.b.lo,q.d.hi,q.e.lo,q.f.hi,q.g.lo⟩ :=
    ⟨high a,low c,high d,low e,high f,low g⟩
  have top : q.Input ⟨q.a.lo,q.b.hi,q.d.lo,q.e.hi,q.f.lo,q.g.hi⟩ :=
    ⟨low a,high c,low d,high e,low f,high g⟩
  have x := max_rows b valid sep ou iv
  have y := max_rows b valid top ou iv
  exact ⟨⟨x.1.1,y.1.2⟩,⟨x.2.1.1,y.2.1.2⟩,⟨x.2.2.1,y.2.2.2⟩⟩

theorem Shape.valid_iff (b : q.Bounded) : Valid q.goals ↔ q.Safe :=
  ⟨necessary b,sufficient b⟩

end Makoto.S1.SplitMix
