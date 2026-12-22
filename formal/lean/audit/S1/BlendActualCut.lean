import BlendContext
import BlendNestedLimits

/-! Use the actual parameters to realize a cut at any admitted counter.
Only written arrays are replaced at the cut. The inherited hypotheses
are satisfied by the same assignment as the arithmetic declarations. -/
namespace Makoto.S1.Blend.Actual
open Projection
open Forest (Cursor Roots Piece)
open Multi (Cell Fills fills_cons fills_append scalar bit fit)
open Cross (Facts Vars)

variable {q : Shape} {d : Input q} {u : Cut} {body : Code} {a b : Roots}
  {k n : Nat} {ρ : Env} {vs : Vars} {hs : Facts} {P : Env → Prop} {p : Piece}

theorem init_ok (bound : q.Bounded) (eq : u.ns = q.sizes) (input : Fixed d ρ)
    (val : ρ.ints u.s.base = ↑(seed u.second d.first d.second)) : Holds ρ u.init := by
  apply Cross.asNum_iff.mpr
  change ρ.ints u.s.base = ρ.ints (seed u.second u.ns.length (u.ns.length+2)) ∧
    Word 64 (ρ.ints u.s.base)
  rw [eq,val]
  unfold seed
  split
  · exact ⟨input.second.symm,fit (Nat.lt_of_le_of_lt d.limit bound.2.2.1)⟩
  exact ⟨input.first.symm,fit (Nat.lt_of_le_of_lt d.high bound.2.1)⟩

theorem Reach.entry_bound (pre : Reach d u.s u.parent k a hs) (bound : q.Bounded)
    (eq : u.ns = q.sizes) (good : Valid ((u.block p).emit vs hs)) :
    seed u.second d.first d.second ≤ u.cap := by
  obtain ⟨τ,⟨ctx,h⟩,slots,_⟩ := pre [scalar (seed u.second d.first d.second)] (fun _ => none)
  have val : τ.ints u.s.base = ↑(seed u.second d.first d.second) := (fills_cons.mp slots).1.1
  have g := (valid_cons.mp good).1 τ (holds_append.mpr ⟨ctx,init_ok bound eq h.input val⟩)
  change τ.ints u.s.base ≤ ↑u.cap at g
  rwa [val,Int.ofNat_le] at g

theorem arrive (bound : q.Bounded) (eq : u.ns = q.sizes) (lim : u.cap < 2^64)
    (js : u.js = cuts q.sizes.length body) (le : n ≤ u.cap)
    (legal : Legal q.sizes b) (stable : Stable body a b)
    (pre : Space u.s.base P) (given : ∀ τ, P τ → Here d u.s u.parent k a τ) :
    Space (u.r+2) fun τ => P τ ∧ Holds τ (u.cut (decide (n > 0))) ∧
      Recorded τ q.sizes u.root b ∧ τ.ints u.r = ↑n := by
  let first := scalar (seed u.second d.first d.second)
  have initial := pre.fill [first] (v := u.s.base+1) rfl
  have next := initial.fill (arrays b u.js) (v := u.r) (by simp [Dispatch.Cut.r,arrays])
  apply (next.fill [scalar n,bit (decide (n > 0))] (v := u.r+2) rfl).map
  rintro τ ⟨⟨⟨h,val,_⟩,arr,_⟩,last,_⟩
  have e := given τ h
  obtain ⟨num,bits⟩ := fills_cons.mp last
  have counter : τ.ints u.r = ↑n := num.1
  have flag : τ.flags (u.r+1) = decide (n > 0) := (fills_cons.mp bits).1.2.1
  refine ⟨h,holds_append.mpr ⟨holds_append.mpr ⟨init_ok bound eq e.input (fills_cons.mp val).1.1,
    Grid.cutFacts_iff.mpr ?_⟩,Grid.counter_iff.mpr ?_⟩,?_,counter⟩
  · intro j mem
    change Projection.Array _ (τ.lists _)
    rw [arrays_at arr mem,eq]
    exact recorded_array legal (mem_cuts.mp (js ▸ mem)).1
  · rw [counter,flag]
    exact ⟨fit (Nat.lt_of_le_of_lt le lim),Int.ofNat_le.mpr le,by simp,rfl⟩
  intro j hj
  unfold Dispatch.Cut.root
  split
  · exact arrays_at arr (by assumption)
  rename_i miss
  have off : body.writes j = false := by simpa [js,mem_cuts,hj] using miss
  simp only [e.roots _ hj,data,stable _ off]

theorem Plan.exit (bound : q.Bounded) (eq : u.ns = q.sizes) (lim : u.cap < 2^64)
    (js : u.js = cuts q.sizes.length body) (legal : Legal q.sizes b) (stable : Stable body a b) :
    Plan d u.s u.parent k a b (u.block p) := by
  intro P pre given
  apply (arrive bound eq lim js (Nat.zero_le _) legal stable pre given).map
  rintro τ ⟨h,cut,roots,_⟩
  exact ⟨h,cut,(given τ h).input,(given τ h).idx,roots⟩

structure Step (d : Input q) (u : Cut) (b : Roots) (k n : Nat) (hs : Facts) (τ : Env) : Prop where
  ctx : Holds τ hs
  cut : Holds τ u.toCut.body
  input : Fixed d τ
  roots : Recorded τ q.sizes u.root b
  idx : τ.ints u.parent = ↑k
  count : τ.ints (u.r+3) = ↑n
  par : τ.ints (u.r+4) = ↑k
  weight : τ.ints (u.r+5) = ↑n
  prod : τ.ints (u.r+6) = ↑n*d.factors u.f
  sum : τ.ints (u.r+7) = ↑k+↑n*d.factors u.f
  result : τ.ints (u.r+8) = ↑k+↑n*d.factors u.f

theorem Reach.step (pre : Reach d u.s u.parent k a hs) (bound : q.Bounded)
    (eq : u.ns = q.sizes) (lim : u.cap < 2^64) (js : u.js = cuts q.sizes.length body)
    (lt : n < u.cap) (legal : Legal q.sizes b) (stable : Stable body a b) :
    Space (u.r+9) (Step d u b k n hs) := by
  have base := arrive bound eq lim js (n := n+1) lt legal stable pre (fun _ h => h.2)
  apply (base.fill (Nested.arithmetic k n (d.factors u.f)) (v := u.r+9) rfl).map
  rintro τ ⟨⟨⟨ctx,h⟩,cut,roots,num⟩,slots,_⟩
  simp only [Nested.arithmetic,fills_cons] at slots
  obtain ⟨v,w,x,y,z,g,l,_⟩ := slots
  exact ⟨ctx,holds_append.mpr ⟨cut,Grid.down_model lt lim num v.1 w.1⟩,h.input,roots,
    h.idx,w.1,x.1,y.1,z.1,g.1,l.1⟩

theorem Reach.fits (pre : Reach d u.s u.parent k a hs) (bound : q.Bounded)
    (eq : u.ns = q.sizes) (lim : u.cap < 2^64) (js : u.js = cuts q.sizes.length body)
    (slot : u.f < q.factors.length) (legal : Legal q.sizes a)
    (good : Valid ((u.block p).emit vs hs)) (pos : 0 < u.cap) :
    (Band.single k).Fits u.cap (singleFactor (d.factors u.f)) := by
  have chosen := pre.step bound eq lim js (n := u.cap-1) (by omega) legal (fun _ _ => rfl)
  obtain ⟨τ,h,_⟩ := chosen [] (fun _ => none)
  have input : τ.ints (u.ns.length+3+u.f) = d.factors u.f := by rw [eq,h.input.factors _ slot]
  have probe : u.Probe hs k (d.factors u.f) :=
    ⟨τ,h.ctx,h.cut,h.idx,h.count,input,h.par,h.weight,h.prod,h.sum⟩
  exact Cut.fits_of_rows probe probe good

theorem Reach.descend (pre : Reach d u.s u.parent k a hs) (bound : q.Bounded)
    (eq : u.ns = q.sizes) (lim : u.cap < 2^64) (js : u.js = cuts q.sizes.length body)
    (slot : u.f < q.factors.length) (lt : n < u.cap)
    (legal : Legal q.sizes b) (stable : Stable body a b)
    (fits : (Band.single k).Fits u.cap (singleFactor (d.factors u.f))) :
    Reach d u.inside (u.r+8) (index k n (d.factors u.f)) b (hs ++ u.facts) := by
  obtain ⟨sa,sb,sw,sh,su,_⟩ := Band.eval (k := k) fits ⟨Nat.le_refl _,Nat.le_refl _⟩ lt
    (single_has d.coeff slot)
  have word : Word 64 (↑k+↑n*d.factors u.f) := by
    unfold SignedScale.Word at sh
    unfold Word
    omega
  apply (pre.step bound eq lim js lt legal stable).map
  intro τ h
  refine ⟨holds_append.mpr ⟨h.ctx,?_⟩,h.input,?_,h.roots⟩
  · simp only [holds_append,Cut.facts,Cut.total,Cut.weighted,Cut.fromCount,Cut.fromParent,
      SignedSlice.cast_iff,SignedSlice.bind_iff,Cut.product,Cut.sum,E.eval,eq,
      h.idx,h.count,h.par,h.weight,h.prod,h.sum,h.result,h.input.factors _ slot]
    exact ⟨⟨⟨⟨⟨h.cut,True.intro,sa⟩,True.intro,sb⟩,True.intro,sw⟩,True.intro,sh⟩,True.intro,word⟩
  rw [h.result,index,Int.toNat_of_nonneg su]

end Makoto.S1.Blend.Actual
