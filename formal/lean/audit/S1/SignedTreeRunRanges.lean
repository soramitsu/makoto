import SignedTreeEval
import ForestRunStep

/-! After the six casts, the range instructions read the computed
endpoints directly. Each binds a fresh pair of checked aliases. -/
namespace Makoto.S1.SignedTree
open Forest (State Roots Delta)
open Loans
open SignedSlice (atU)
open SplitMix (Values)

variable {q : Shape} {s t : Frame} {a : Roots} {p : Values}
  {r src dst l h : Nat}

theorem Shape.layout_bounds (q : Shape) :
    6 ≤ q.base ∧ q.base ≤ q.start ∧ q.start ≤ q.first ∧ q.dst = q.first+6 := by
  simp [Shape.base,Shape.start,Shape.first,Shape.dst,Nat.add_assoc] <;> omega

theorem Slots.keep (slots : Slots q s p) (same : ∀ j < q.dst, t j = s j) : Slots q t p := by
  have := q.layout_bounds
  obtain ⟨l,h,m,n,u,v⟩ := slots
  exact ⟨(same _ (by omega)).trans l,(same _ (by omega)).trans h,(same _ (by omega)).trans m,
    (same _ (by omega)).trans n,(same _ (by omega)).trans u,(same _ (by omega)).trans v⟩

def checkRange (root src dst site : Nat) (s : Frame) :=
  (execute ⟨6,site⟩ s (.range ⟨root,[]⟩ (.copy src) (.copy (src+1)) dst (dst+1))).toOption

def Shape.checkRanges (q : Shape) (s : Frame) : Option Frame := do
  let t ← checkRange 0 q.first (q.dst+2) (q.site+2) s
  let u ← checkRange 1 (q.first+2) (q.dst+4) (q.site+3) t
  checkRange 2 (q.first+4) (q.dst+6) (q.site+4) u

theorem checkRange_ok (site : Nat) (base : State q.sizes s a) (root : r < 3)
    (far : 3 ≤ dst) (lo : s src = some (.num .usize l)) (hi : s (src+1) = some (.num .usize h))
    (ord : l < h) (limit : h ≤ Forest.size q.sizes r) (small : h < 2^64) :
    ∃ t, checkRange r src dst site s = some t ∧ State q.sizes t a ∧
      Chain.Ends t dst l h ∧ Delta 3 dst (dst+2) s t := by
  let u := atU s dst l
  let t := atU u (dst+1) h
  have read : readView s ⟨r,[]⟩ = some ⟨.array (a r),some⟩ := by
    simp [readView,view,base.root _ root,descend,Value.allowed,
      allowed_all_iff.mpr ((base.typed _ root).live .read)]
  have inside : h ≤ (a r).length := by rwa [base.len _ root]
  refine ⟨t,?_,(base.slot _ far).slot _ (show 3 ≤ dst+1 by omega),?_,
    (Delta.slot s _ (by omega) (by omega)).trans (Delta.slot u _ (by omega) (by omega))⟩
  · simp only [checkRange,execute,Forest.copied lo,Forest.copied hi,Bind.bind,Except.bind,
      need,Value.num,read,Value.elems]
    rw [if_neg (by simp),if_neg (by omega)]
    rfl
  simp [Chain.Ends,index,t,u,atU,setSlot,Value.num,Forest.fits small,
    Forest.fits (show l < 2^64 by omega),guard]

theorem ranges_ok (base : State q.sizes s a) (slots : Slots q s p)
    (ord : p.call.Bounded 3) (fit : p.call.Fits q.sizes 0) :
    ∃ t, q.checkRanges s = some t ∧ State q.sizes t a ∧
      Forest.Checked p.call t q.dst 0 .compact ∧ Delta 3 (q.dst+2) (q.dst+8) s t := by
  have := q.layout_bounds
  obtain ⟨l,h,m,n,u,v⟩ := slots
  obtain ⟨o₁,o₂,o₃,_⟩ := ord
  simp only [Forest.Arg.Bounded,Values.call] at o₁ o₂ o₃
  simp only [Forest.Call.Fits,Forest.Arg.Fits,Values.call,Nat.zero_add] at fit
  obtain ⟨a₁,a₂,a₃⟩ := fit
  obtain ⟨s₁,r₁,b₁,e₁,f₁⟩ := checkRange_ok (r := 0) (dst := q.dst+2) (q.site+2)
    base (by decide) (by omega) l h a₁.1 a₁.2 (by omega)
  obtain ⟨s₂,r₂,b₂,e₂,f₂⟩ := checkRange_ok (r := 1) (dst := q.dst+4) (src := q.first+2)
    (q.site+3) b₁ (by decide) (by omega)
    ((f₁.off _ (by omega) (by omega)).trans m) ((f₁.off _ (by omega) (by omega)).trans n)
    a₂.1 a₂.2 (by omega)
  have f : Delta 3 (q.dst+2) (q.dst+6) s s₂ :=
    (f₁.widen (by omega) (by omega)).trans (f₂.widen (by omega) (by omega))
  obtain ⟨t,r₃,b₃,e₃,f₃⟩ := checkRange_ok (r := 2) (dst := q.dst+6) (src := q.first+4)
    (q.site+4) b₂ (by decide) (by omega)
    ((f.off _ (by omega) (by omega)).trans u) ((f.off _ (by omega) (by omega)).trans v)
    a₃.1 a₃.2 (by omega)
  have g : Delta 3 (q.dst+4) (q.dst+8) s₁ t :=
    (f₂.widen (by omega) (by omega)).trans (f₃.widen (by omega) (by omega))
  refine ⟨t,by simp [Shape.checkRanges,r₁,r₂,r₃],b₃,?_,
    (f.widen (by omega) (by omega)).trans (f₃.widen (by omega) (by omega))⟩
  constructor <;> simp only [Values.call,Nat.zero_add,Forest.Layout.compact,Nat.add_zero,Nat.add_assoc]
  · exact e₁.agree (g.off _ (by omega) (by omega)) (g.off _ (by omega) (by omega))
  · exact e₂.agree (f₃.off _ (by omega) (by omega)) (f₃.off _ (by omega) (by omega))
  exact e₃

end Makoto.S1.SignedTree
