import GridRunCode

/-! Recover the six independently evaluated bounds in their checked
slots. The instantiated call already contains absolute bounds, so its
common translation in the Forest frame lemmas is zero. -/
namespace Makoto.S1.Grid
open Forest (Roots State Delta Checked size_small)
open Chain (Ends)
open Loans

structure Counters (s : Frame) (r n k : Nat) : Prop where
  outer : s (r+3) = some (.num .usize n)
  inner : s (r+6) = some (.num .usize k)

variable {ns : List Nat} {a : Roots} {s t : Frame} {b : Arg} {g : Call}
  {r n k dst site lo hi : Nat}

theorem Counters.keep (idx : Counters s r n k) {roots : Nat}
    (d : Delta roots lo hi s t) (far : roots ≤ r) (late : r+6 < lo) :
    Counters t r n k :=
  ⟨(d.off _ (by omega) (by omega)).trans idx.outer,
    (d.off _ (by omega) (by omega)).trans idx.inner⟩

theorem Index.compute_ok (e : Index) (site dst : Nat) (idx : Counters s r n k)
    (small : e.atPoint n k < 2^64) :
    e.compute site r dst s = some (setSlot s dst (some (.num .usize (e.atPoint n k)))) := by
  have read : s (e.source r) = some (.num .usize (e.base n k)) := by
    unfold source base
    split
    · exact idx.inner
    exact idx.outer
  unfold compute atPoint
  rw [Forest.compute ⟨6,site⟩ read (d := e.offset) small]
  rfl

theorem Arg.specialize (tiny : ∀ z ∈ ns, z ≤ 65535)
    (ord : b.Bounded ns.length) (fit : b.Fits ns n k) :
    (b.atPoint n k).Bounded ns.length ∧ (b.atPoint n k).Fits ns 0 := by
  have bound := size_small tiny b.root
  obtain ⟨low,high⟩ := fit
  exact ⟨⟨ord.1,show b.lo.atPoint n k < 2^64 by omega,
    show b.hi.atPoint n k < 2^64 by omega⟩,low,by rw [Nat.zero_add]; exact high⟩

theorem Call.specialize (tiny : ∀ z ∈ ns, z ≤ 65535)
    (ord : g.Bounded ns.length) (fit : g.Fits ns n k) :
    (g.atPoint n k).Bounded ns.length ∧ (g.atPoint n k).Fits ns 0 := by
  have x := Arg.specialize tiny ord.1 fit.1
  have y := Arg.specialize tiny ord.2.1 fit.2.1
  have z := Arg.specialize tiny ord.2.2.1 fit.2.2
  exact ⟨⟨x.1,y.1,z.1,ord.2.2.2⟩,x.2,y.2,z.2⟩

theorem Arg.check_ok (site : Nat) (base : State ns s a) (idx : Counters s r n k)
    (far : ns.length ≤ r) (early : r+6 < dst) (tiny : ∀ z ∈ ns, z ≤ 65535)
    (ord : b.Bounded ns.length) (fit : b.Fits ns n k) :
    ∃ t, b.check site r dst s = some t ∧ State ns t a ∧
      Ends t (dst+2) (b.lo.atPoint n k) (b.hi.atPoint n k) ∧
      Delta ns.length dst (dst+4) s t := by
  let l := b.lo.atPoint n k
  let h := b.hi.atPoint n k
  let t := setSlot s dst (some (.num .usize l))
  let u := setSlot t (dst+1) (some (.num .usize h))
  let v := setSlot u (dst+2) (some (.num .usize l))
  let w := setSlot v (dst+3) (some (.num .usize h))
  have sl : l < 2^64 := (specialize tiny ord fit).1.2.1
  have sh : h < 2^64 := (specialize tiny ord fit).1.2.2
  have first : Delta ns.length dst (dst+4) s t := Delta.slot s _ (by omega) (by omega)
  have tu : State ns u a := (base.slot _ (by omega)).slot _ (by omega)
  have step₁ := b.lo.compute_ok site dst idx sl
  have step₂ := b.hi.compute_ok (site+1) (dst+1) (idx.keep first far early) sh
  have step₃ := Forest.copied_range (s := u) (dst := dst) (l := l) (h := h) ⟨6,site+2⟩
    ((slot_frame t _ (show dst ≠ dst+1 by omega)).trans (if_pos rfl)) (if_pos rfl) (tu.root _ ord.1)
    (base.typed _ ord.1) fit.1 (by rw [base.len _ ord.1]; exact fit.2)
  refine ⟨w,?_,(tu.slot _ (by omega)).slot _ (by omega),?_,?_⟩
  · dsimp only [u,t,h,l] at step₂ step₃
    simp only [check,step₁,step₂,step₃,Except.toOption,Bind.bind,Option.bind]
    rfl
  · change Ends w (dst+2) l h
    simp [Ends,index,w,v,setSlot,Value.num,Forest.fits sl,Forest.fits sh,guard]
  · exact first.trans ((Delta.slot t _ (by omega) (by omega)).trans
      ((Delta.slot u _ (by omega) (by omega)).trans (Delta.slot v _ (by omega) (by omega))))

theorem Call.ranges_ok (site : Nat) (base : State ns s a) (idx : Counters s r n k)
    (far : ns.length ≤ r) (early : r+6 < dst) (tiny : ∀ z ∈ ns, z ≤ 65535)
    (ord : g.Bounded ns.length) (fit : g.Fits ns n k) :
    ∃ u, g.ranges site r dst s = some u ∧ State ns u a ∧ Checked (g.atPoint n k) u dst 0 ∧
      Delta ns.length (dst+2) (dst+14) s u := by
  obtain ⟨p,r₁,b₁,e₁,f₁⟩ := Arg.check_ok (dst := dst+2) (site+2) base idx far
    (by omega) tiny ord.1 fit.1
  obtain ⟨q,r₂,b₂,e₂,f₂⟩ := Arg.check_ok (dst := dst+6) (site+5) b₁ (idx.keep f₁ far (by omega)) far
    (by omega) tiny ord.2.1 fit.2.1
  obtain ⟨u,r₃,b₃,e₃,f₃⟩ := Arg.check_ok (dst := dst+10) (site+8) b₂
    ((idx.keep f₁ far (by omega)).keep f₂ far (by omega)) far (by omega) tiny ord.2.2.1 fit.2.2
  have f : Delta ns.length (dst+6) (dst+14) p u :=
    (f₂.widen (by omega) (by omega)).trans (f₃.widen (by omega) (by omega))
  refine ⟨u,by simp [ranges,r₁,r₂,r₃],b₃,?_,
    (f₁.widen (by omega) (by omega)).trans (f.widen (by omega) (by omega))⟩
  constructor <;> simp only [Call.atPoint,Arg.atPoint,Nat.zero_add]
  · exact e₁.agree (f.off _ (by omega) (by omega)) (f.off _ (by omega) (by omega))
  · exact e₂.agree (f₃.off _ (by omega) (by omega)) (f₃.off _ (by omega) (by omega))
  exact e₃

end Makoto.S1.Grid
