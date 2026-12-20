import MultiLayout

/-! Use valid bounds rows to construct all the premises of the next
site. At index zero every positive-capacity guard is taken. -/
namespace Makoto.S1.Multi
open Projection
open Cross (Vars Facts test lengthEq array less asNum dec rank)

variable {ρ : Env} {n m k i cap : Nat} {s : Cursor} {rev : Bool} {fixed : Option Nat}
  {c : Code} {vs : Vars} {hs : Facts}

theorem sample_ok
    (lit : fixed.getD 0 < 2^64) (small : k < 2^64)
    (good : Valid ((s.single i rev fixed).emit vs hs))
    (pre : Holds ρ hs) (idx : ρ.ints i = ↑k) (roots : Zero ρ n m s.root)
    (layout : Fills ρ s.base (samples n m k fixed)) :
    Holds ρ (s.single i rev fixed).facts ∧ Zero ρ n m (s.single i rev fixed).next.root ∧
      fixed.getD k < (if rev then m else n) ∧ k < (if rev then n else m) := by
  obtain ⟨slots,out⟩ := fills_append.mp layout
  simp only [fills_cons] at slots
  obtain ⟨a,b,x,y,_⟩ := slots
  have u : ρ.ints s.base = ↑(fixed.getD k) := a.1
  have v : ρ.ints (s.base+1) = ↑k := b.1
  have w : ρ.ints (s.base+2) = 0 := x.1
  have z : ρ.ints (s.base+3) = 0 := y.1
  have next : Zero ρ n m (s.base+4) := out.zero
  have val : (arg i fixed).eval ρ 0 = (↑(fixed.getD k) : Int) := by
    cases fixed <;> simp [arg,E.eval,idx]
  have small' : fixed.getD k < 2^64 := by cases fixed <;> assumption
  obtain ⟨p,t⟩ := valid_cons.mp good
  have left := check_iff.mp (p ρ pre)
  rw [val] at left
  have first : Holds ρ (index (rootAt s.root rev) s.base (arg i fixed)) := by
    rw [index_iff,u,val]
    exact ⟨⟨rfl,by unfold Word; omega⟩,left⟩
  have right := check_iff.mp ((valid_cons.mp t).1 ρ (holds_append.mpr ⟨pre,first⟩))
  change ρ.ints i < ↑(ρ.lists (rootAt s.root (!rev))).length at right
  rw [idx] at right
  refine ⟨single_iff.mpr ⟨⟨first,?_⟩,?_,?_,?_⟩,next,?_⟩
  · rw [index_iff,v,E.eval,idx]
    exact ⟨⟨rfl,by unfold Word; omega⟩,right⟩
  · rw [w,Word]; omega
  · rw [z,Word]; omega
  · cases rev <;> simp [rootAt,roots.1,roots.2,next.1,next.2,w,z,zeros_set]
  · cases rev <;> simp [rootAt,roots.lengths.1,roots.lengths.2] at left right ⊢ <;>
      exact ⟨left,right⟩

theorem Code.probe_ok (bound : c.bounded = true) (small : k < 2^64)
    (good : Valid ((c.gen i s).emit vs hs))
    (pre : Holds ρ hs) (idx : ρ.ints i = ↑k) (roots : Zero ρ n m s.root)
    (layout : Fills ρ s.base (c.probe n m k)) :
    Holds ρ (c.gen i s).facts ∧ Zero ρ n m (c.gen i s).next.root ∧
      (k = 0 → c.fits n m = true) := by
  induction c generalizing s vs hs with
  | done => exact ⟨holds_nil _,roots,fun _ => rfl⟩
  | call rev fixed more ih =>
    simp only [bounded,Bool.and_eq_true,decide_eq_true_eq] at bound
    obtain ⟨v,rest⟩ := ArrayCall.valid_append.mp good
    obtain ⟨lay,tail⟩ := fills_append.mp layout
    obtain ⟨facts,out,lim,_⟩ := sample_ok bound.1 small v pre idx roots lay
    obtain ⟨done,last,fits⟩ := ih bound.2 rest (holds_append.mpr ⟨pre,facts⟩) out tail
    refine ⟨holds_append.mpr ⟨facts,done⟩,last,fun h => Bool.and_eq_true_iff.mpr ⟨?_,fits h⟩⟩
    cases fixed with
    | none => rfl
    | some z => exact decide_eq_true lim
  | guard cap yes more inside ih =>
    simp only [bounded,Bool.and_eq_true,decide_eq_true_eq] at bound
    obtain ⟨⟨⟨⟨pos,_⟩,_⟩,b⟩,bm⟩ := bound
    let arm := yes.gen i s.enter
    let a := s.choose i cap arm
    obtain ⟨v,rest⟩ := ArrayCall.valid_append.mp good
    obtain ⟨lay,tail⟩ := fills_append.mp layout
    obtain ⟨start,joined⟩ := fills_append.mp lay
    obtain ⟨flag,child⟩ := fills_cons.mp start
    have val : ρ.flags s.base = decide (k < cap) := flag.2.1
    have fact : (guardFact s.base i cap).eval ρ 0 := by
      change ρ.flags s.base = decide (ρ.ints i < ↑cap)
      simp [val,idx]
    have off : arm.next.base = s.base+(1+(yes.probe n m k).length) := by
      unfold arm; rw [Code.layout yes s.enter n m k i]
      simp [Cursor.enter,Nat.add_assoc]
    have out : Zero ρ n m arm.next.base := by
      rw [off]; simpa only [List.length_append,List.length_cons,List.length_nil] using joined.zero
    have next : Fills ρ a.next.base (more.probe n m k) := by
      change Fills ρ (arm.next.base+2) _
      rw [off]
      simpa only [List.length_append,List.length_cons,List.length_nil,arrays] using tail
    have active (on : ρ.flags s.base = true) :
        Holds ρ arm.facts ∧ Zero ρ n m arm.next.root ∧ (k = 0 → yes.fits n m = true) :=
      inside (s := s.enter) b v (holds_append.mpr
        ⟨pre,holds_cons.mpr ⟨fact,Cross.holds_one.mpr on⟩⟩) roots child
    have facts : Holds ρ a.facts := by
      refine holds_append.mpr ⟨Cross.holds_one.mpr fact,join_iff.mpr ⟨?_,?_⟩⟩
      · intro on
        obtain ⟨done,z,_⟩ := active on
        exact ⟨done,out.1.trans z.1.symm,out.2.trans z.2.symm⟩
      · exact fun _ => ⟨out.1.trans roots.1.symm,out.2.trans roots.2.symm⟩
    obtain ⟨done,last,fits⟩ := ih (s := a.next) bm rest (holds_append.mpr ⟨pre,facts⟩) out next
    refine ⟨holds_append.mpr ⟨facts,done⟩,last,fun h => Bool.and_eq_true_iff.mpr ⟨?_,fits h⟩⟩
    exact (active (by simp [val,h,pos])).2.2 h

end Makoto.S1.Multi
