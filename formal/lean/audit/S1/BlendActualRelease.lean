import BlendDerive
import BlendNested

/-! Recover execution and all length posts directly from the ordered rows.
The initial valuation uses the supplied byte arrays, both countdowns and
each runtime coefficient. A single legal input witnesses feasibility at exit. -/
namespace Makoto.S1.Blend
open Projection Windows
open Forest (Roots State effect trace)
open Multi (Cell fills_cons fills_append scalar fit)

variable {q : Shape} {a : Roots} {ρ : Env}

namespace Actual

theorem entry_ok {d : Input q} (bound : q.Bounded) (legal : Legal q.sizes a)
    (inp : Fixed d ρ) (roots : Recorded ρ q.sizes id a) : Holds ρ q.entry := by
  let n := q.sizes.length
  simp only [Shape.entry,holds_append,Forest.arrays_iff,holds_cons,holds_nil,
    word_iff,Cross.less,E.eval,and_true,inp.first,inp.second,inp.arg]
  refine ⟨⟨⟨⟨?_,fit (Nat.lt_of_le_of_lt d.high bound.2.1),d.small,
    fit (Nat.lt_of_le_of_lt d.limit bound.2.2.1)⟩,?_⟩,
    Int.ofNat_le.mpr d.low,Int.ofNat_le.mpr d.high,Int.ofNat_le.mpr d.limit⟩,?_⟩
  · intro r hr
    change Projection.Array _ (ρ.lists (0+r))
    rw [Nat.zero_add,show ρ.lists r = _ from roots r hr]
    exact recorded_array legal hr
  · intro t ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    have lt := List.mem_range.mp hr
    apply SignedSlice.signed_iff.mpr
    change SignedScale.Word (ρ.ints (n+3+r))
    rw [inp.factors r lt]
    exact (d.coeff _ lt).1
  intro t ht
  obtain ⟨r,hr,ht⟩ := List.mem_flatMap.mp ht
  have lt := List.mem_range.mp hr
  have b : Holds ρ (SignedSlice.bounds (q.factor r) (n+3+r)) := by
    simp only [n,SignedSlice.bounds,holds_cons,holds_nil,and_true,E.eval,
      SignedSlice.eval_literal,inp.factors r lt]
    exact (d.coeff _ lt).2
  exact b t ht

theorem first (bound : q.Bounded) (d : Input q) (legal : Legal q.sizes a) :
    Reach d (startCursor q.sizes.length q.factors.length) q.sizes.length d.first a q.entry := by
  let js := List.range q.sizes.length
  let ns := arrays a js
  let vals := [scalar d.first,{number := d.arg},scalar d.second]
  let fs : List Cell := (List.range q.factors.length).map fun r => {number := d.factors r}
  have n : ns.length = q.sizes.length := by simp [ns,arrays,js]
  have vs : vals.length = 3 := rfl
  have len : 0 + (ns ++ vals ++ fs).length =
      (startCursor q.sizes.length q.factors.length).base := by
    simp [n,vs,fs,Nat.add_assoc,startCursor]
  apply (Space.empty.fill _ len).map
  rintro τ ⟨_,l,_⟩
  simp only [fills_append,List.length_append,n,vs,Nat.zero_add] at l
  obtain ⟨⟨arr,init⟩,factors⟩ := l
  simp only [vals,fills_cons] at init
  obtain ⟨lo,arg,hi,_⟩ := init
  have inp : Fixed d τ := by
    refine ⟨lo.1,arg.1,hi.1,?_⟩
    intro j hj
    exact (factors j {number := d.factors j} (by simp [fs,hj])).1
  have roots : Recorded τ q.sizes id a := by
    intro j hj
    have e := (arr j {bytes := data a j} (by simp [ns,arrays,js,hj])).2.2
    simpa only [Nat.zero_add,id] using e
  exact ⟨entry_ok bound legal inp roots,inp,lo.1,roots⟩

theorem full {oracle : Heap.Oracle} {cursor : Nat} (bound : q.Bounded) (good : Valid q.goals)
    (d : Input q) (legal : Legal q.sizes a) : Derived d oracle q.code d.first cursor a := by
  simp only [Shape.goals,ArrayCall.valid_append] at good
  exact derive bound bound.2.2.2.2.2.1 good.1.2 legal (first bound d legal)

end Actual

theorem Shape.correct_of_valid (bounded : q.Bounded) (valid : Valid q.goals) : q.Correct := by
  intro oracle cursor s a i j x cs base ps small free low pre pre' coeff
  have ok := Actual.full (oracle := oracle) (cursor := cursor) bounded valid
    ⟨i,j,x,cs,low,pre,pre',small,coeff⟩ (a := a) ⟨s,base⟩
  have reads (r d : Nat) :
      (effect oracle x (q.schedule oracle x i j cs cursor a) cursor a r)[d]? =
      (trace oracle (q.schedule oracle x i j cs cursor a) cursor (.cell r d)).get a x :=
    Forest.trace_get ok.within base.len (.cell r d)
  refine ⟨Code.run_live 0 oracle cursor bounded coeff small bounded.2.2.2.2.2.1
    ok.live base ps ps.first (by omega) (by omega) (by omega) free,reads,?_,?_⟩
  · intro r d off
    rw [reads,Forest.trace_off off]
    rfl
  · intro r d draw src
    obtain ⟨lo,hi,yes⟩ := Forest.trace_box src
    exact ⟨lo,hi,yes,(reads r d).trans (by rw [src]; rfl)⟩

theorem Shape.posts_of_valid (bound : q.Bounded) (valid : Valid q.goals) : q.PostsOK := by
  have exit := (ArrayCall.valid_append.mp valid).2
  let f : Forest.Shape := ⟨q.sizes,.straight q.l,.done,q.posts⟩
  apply (Forest.posts_iff (q := f) (site := q.piece.next.site) (hs := q.entry ++ q.piece.facts)
    (rs := q.piece.next.root) (vs := inputs q.sizes.length q.factors.length ++ q.piece.vars)
    (Shape.post_roots bound) ?_ ?_).mp exit
  · let d : Actual.Input q := ⟨q.low,q.m,0,Nested.coeff q false,Nat.le_refl _,bound.2.2.2.1,
      Nat.le_refl _,by decide,Nested.coeff_ok bound⟩
    let a : Roots := fun j => List.replicate (Forest.size q.sizes j) (.num .u8 0)
    have legal : Legal q.sizes a := by
      refine ⟨fun j => some (.array (a j)),fun _ _ => rfl,fun _ _ => List.length_replicate,?_⟩
      intro j _ v mem
      exact ⟨0,(List.mem_replicate.mp mem).2,by decide⟩
    have ok := Actual.full (oracle := fun _ => false) (cursor := 0) bound valid d legal
    have endAt := (Actual.first bound d legal).after (p := q.piece) (ok.plan _ _ _)
    obtain ⟨τ,⟨hs,_⟩,_⟩ := endAt [] (fun _ => none)
    exact ⟨τ,hs⟩
  intro τ h
  obtain ⟨entry,after⟩ := holds_append.mp h
  exact Code.lengths (s := startCursor q.sizes.length q.factors.length) (entry_info entry).1 after

variable {bytes : CoreBytes.Bytes} {v : Inventory}

theorem execution_of_valid (source : CoreBytes.Projected bytes decode q)
    (seen : Matches q v) (valid : Valid v.rows) : ∃ p, Execution bytes q v p := by
  obtain ⟨p,schema,shape,sites⟩ := connected source
  have good : Valid q.goals := seen.raw.symm ▸ valid
  exact ⟨p,schema,shape,seen,valid,sites,sites.order seen,replay_fn shape sites,
    Shape.correct_of_valid (bounded shape) good,Shape.posts_of_valid (bounded shape) good⟩

theorem released_of_valid (source : CoreBytes.Projected bytes decode q)
    (seen : Matches q v) (valid : Valid v.rows) :
    ∀ t, CoreBytes.Projected bytes decode t → t.Correct := by
  intro t read
  cases source.unique read
  obtain ⟨_,run⟩ := execution_of_valid source seen valid
  exact run.correct

end Makoto.S1.Blend
