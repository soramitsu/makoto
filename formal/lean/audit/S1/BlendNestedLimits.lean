import BlendNestedCut

/-! To recover the bounds, first take the last possible counter in both
models. To propagate the *next* endpoints, choose either that counter
or zero according to the sign of the selected coefficient. -/
namespace Makoto.S1.Blend.Nested
open Projection
open Forest (Cursor Piece)
open Multi (Cell Fills fills_cons scalar)
open Chain (pick)
open Cross (Vars Facts)

def arithmetic (k n : Nat) (c : Int) : List Cell :=
  let prod := ↑n*c
  [scalar n,scalar n,scalar k,scalar n,{number := prod},{number := ↑k+prod},{number := ↑k+prod}]

variable {q : Shape} {high : Bool} {k n : Nat} {a : Cut} {body : Code} {p : Piece}
  {hs : Facts} {vs : Vars} {frozen : List Pin} {hist : List Test} {f : Paint} {u : Band}

structure Extended (q : Shape) (high : Bool) (f : Paint) (a : Cut)
    (k n : Nat) (hs : Facts) (ρ : Env) : Prop where
  inputs : Inputs q high ρ
  parent : ρ.ints a.parent = ↑k
  roots : Painted ρ f q.sizes a.root
  count : ρ.ints (a.r+3) = ↑n
  par : ρ.ints (a.r+4) = ↑k
  weight : ρ.ints (a.r+5) = ↑n
  prod : ρ.ints (a.r+6) = ↑n*coeff q high a.f
  sum : ρ.ints (a.r+7) = ↑k+↑n*coeff q high a.f
  result : ρ.ints (a.r+8) = ↑k+↑n*coeff q high a.f
  prior : ∀ v ≥ a.r+9, Holds (pick ρ v) hs ∧ Holds (pick ρ v) a.toCut.body

theorem Arrive.step (lim : a.cap < 2^64) (lt : n < a.cap)
    (h : Arrive q high f a k (n+1) hs) (ys : List Cell) :
    ∃ τ, Fills τ (a.r+9) ys ∧ Extended q high f a k n hs τ := by
  obtain ⟨τ,lay,inputs,idx,roots,eq,ready⟩ := h (arithmetic k n (coeff q high a.f) ++ ys)
  simp only [arithmetic,List.cons_append,List.nil_append,fills_cons] at lay
  obtain ⟨v,w,x,y,z,a1,a2,out⟩ := lay
  refine ⟨τ,out,inputs,idx,roots,w.1,x.1,y.1,z.1,a1.1,a2.1,?_⟩
  intro j after
  obtain ⟨pre,cut⟩ := holds_append.mp (ready j (by omega))
  have step := Grid.down_model (ρ := τ) (u := a.r) lt lim eq v.1 w.1
  exact ⟨pre,holds_append.mpr ⟨cut,Grid.down_iff.mpr ((Grid.down_iff (ρ := τ)).mp step)⟩⟩

theorem Flexible.probe (bound : q.Bounded) (eq : a.ns = q.sizes) (lim : a.cap < 2^64)
    (slot : a.f < q.factors.length) (pos : 0 < a.cap)
    (pre : Flexible q high frozen hist a.s a.parent k hs) :
    a.Probe hs k (coeff q high a.f) := by
  obtain ⟨g,reach⟩ := pre.one
  have hit : Arrive q high g a k (a.cap-1+1) hs :=
    reach.cut bound eq lim (by omega) (fun _ _ _ => rfl)
  obtain ⟨τ,_,e⟩ := hit.step lim (by omega) []
  obtain ⟨ctx,live⟩ := e.prior _ (Nat.le_refl _)
  have c : τ.ints (a.ns.length+3+a.f) = coeff q high a.f := by rw [eq,e.inputs.factors _ slot]
  exact ⟨_,ctx,live,e.parent,e.count,c,e.par,e.weight,e.prod,e.sum⟩

theorem Both.fits (bound : q.Bounded) (eq : a.ns = q.sizes) (lim : a.cap < 2^64)
    (slot : a.f < q.factors.length) (pos : 0 < a.cap)
    (pre : Both q frozen hist a.s a.parent u hs)
    (valid : Valid ((a.block p).emit vs hs)) : u.Fits a.cap (q.factor a.f) :=
  Cut.fits_of_rows ((pre false).probe bound eq lim slot pos)
    ((pre true).probe bound eq lim slot pos) valid

theorem Extended.finish {τ : Env} (e : Extended q high f a k n hs τ) (eq : a.ns = q.sizes)
    (slot : a.f < q.factors.length) (fits : InRange k n (coeff q high a.f)) :
    τ.ints (a.r+8) = ↑(index k n (coeff q high a.f)) ∧
    ∀ v ≥ a.r+9, Holds (pick τ v) (hs ++ a.facts) := by
  obtain ⟨sa,sb,sw,sh,su⟩ := fits
  constructor
  · rw [e.result,index,Int.toNat_of_nonneg su.1]
  intro v later
  obtain ⟨ctx,cut⟩ := e.prior v later
  simp only [holds_append,Cut.facts,Cut.total,Cut.weighted,Cut.fromCount,Cut.fromParent,
    SignedSlice.cast_iff,SignedSlice.bind_iff,Cut.product,Cut.sum,E.eval,pick,eq,
    e.parent,e.count,e.par,e.weight,e.prod,e.sum,e.result,e.inputs.factors _ slot]
  exact ⟨ctx,⟨⟨⟨⟨cut,True.intro,sa⟩,True.intro,sb⟩,True.intro,sw⟩,True.intro,sh⟩,True.intro,su⟩

def choose (cap : Nat) (c : Int) (high : Bool) : Nat :=
  if high then if 0 ≤ c then cap-1 else 0 else if c ≤ 0 then cap-1 else 0

theorem choose_lt {cap : Nat} {c : Int} (pos : 0 < cap) : choose cap c high < cap := by
  unfold choose
  split <;> split <;> omega

theorem extremum (u : Band) (cap f : Nat) (q : Shape) (high : Bool) :
    index (point u high) (choose cap (coeff q high f) high) (coeff q high f) =
      point (u.next cap (q.factor f)) high := by
  have nn := Int.natCast_nonneg (cap-1)
  cases high
  · simp only [choose,point,coeff,index,Band.next,down,Bool.false_eq_true,if_false]
    split
    · rename_i h
      rw [Int.min_eq_right (Int.mul_nonpos_of_nonneg_of_nonpos nn h)]
    rename_i h
    rw [Int.min_eq_left (Int.mul_nonneg nn (by omega)),Int.natCast_zero,Int.zero_mul]
  · simp only [choose,point,coeff,index,Band.next,up,if_true]
    split
    · rename_i h
      rw [Int.max_eq_right (Int.mul_nonneg nn h)]
    rename_i h
    rw [Int.max_eq_left (Int.mul_nonpos_of_nonneg_of_nonpos nn (by omega)),Int.natCast_zero,Int.zero_mul]

theorem ordered {cap : Nat} {b : SignedSlice.Bounds} (ord : u.lo ≤ u.hi) :
    (u.next cap b).lo ≤ (u.next cap b).hi := by
  simp only [Band.next,down,up]
  omega

theorem point_mem (ord : u.lo ≤ u.hi) (high : Bool) : u.Has (point u high) := by
  cases high
  · exact ⟨Nat.le_refl _,ord⟩
  exact ⟨ord,Nat.le_refl _⟩

theorem Both.descend (bound : q.Bounded) (eq : a.ns = q.sizes)
    (js : a.js = cuts q.sizes.length body) (lim : a.cap < 2^64)
    (slot : a.f < q.factors.length) (pos : 0 < a.cap) (ord : u.lo ≤ u.hi)
    (pre : Both q frozen hist a.s a.parent u hs)
    (fits : u.Fits a.cap (q.factor a.f)) :
    Both q (keep (hist.map (pin u) ++ frozen) body) [] a.inside (a.r+8) (u.next a.cap (q.factor a.f))
      (hs ++ a.facts) := by
  intro high
  let c := coeff q high a.f
  let n := choose a.cap c high
  have lt : n < a.cap := choose_lt pos
  have range : InRange (point u high) n c :=
    (Band.fits_iff ord (Shape.factor_ordered bound slot) pos).mp fits _ _ _
      (point_mem ord high) lt (coeff_ok bound _ slot)
  obtain ⟨old,ok,access⟩ := (pre high).recolor bound eq lim js (n := n+1) lt
  refine ⟨old,by simp [Agree],?_⟩
  intro f _ same ys
  have retained : Agree f (point u high) (retain hist body.writes) := by
    intro p mem
    obtain ⟨prev,off⟩ := List.mem_filter.mp mem
    have root := List.mem_map_of_mem (f := pin u) prev
    have fixed := same (pin u p) (List.mem_filter.mpr ⟨List.mem_append.mpr (Or.inl root),off⟩)
    have val : f p.r (point u high + p.o) = old p.r (point u high + p.o) := by
      cases high <;> exact fixed
    rw [val]
    exact ok _ prev
  have fixed : ∀ p ∈ keep frozen body, f p.root (p.address high) = old p.root (p.address high) := by
    intro j mem
    obtain ⟨prior,off⟩ := List.mem_filter.mp mem
    exact same _ (List.mem_filter.mpr ⟨List.mem_append.mpr (Or.inr prior),off⟩)
  obtain ⟨τ,lay,e⟩ := (access f retained fixed).step lim lt ys
  obtain ⟨idx,all⟩ := e.finish eq slot range
  rw [show n = choose a.cap (coeff q high a.f) high from rfl,extremum] at idx
  exact ⟨τ,lay,e.inputs,idx,e.roots,all⟩

end Makoto.S1.Blend.Nested
