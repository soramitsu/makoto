import ForestRunFrame

/-! Execute both additions before checking an argument. Actual range
slots hold the computed endpoints, independently for all three loans. -/
namespace Makoto.S1.Forest

open Chain (Ends)
open Loans

def Arg.check (b : Arg) (site src dst : Nat) (s : Frame) : Option Frame := do
  let t ← (execute ⟨6,site⟩ s (.bind dst (.binary .add (.copy src)
    (.const (.num .usize b.lo))))).toOption
  let u ← (execute ⟨6,site+1⟩ t (.bind (dst+1) (.binary .add (.copy src)
    (.const (.num .usize b.hi))))).toOption
  (execute ⟨6,site+2⟩ u (.range ⟨b.root,[]⟩ (.copy dst) (.copy (dst+1))
    (dst+2) (dst+3))).toOption

def Call.ranges (g : Call) (site src dst : Nat) (s : Frame) : Option Frame := do
  let t ← g.a.check (site+2) src (dst+2) s
  let u ← g.b.check (site+5) src (dst+6) t
  g.c.check (site+8) src (dst+10) u

-- Offsets from the first slot beyond the option and box. The standard
-- lowering interleaves additions with range checks. Precomputed endpoints
-- instead leave three consecutive pairs of range aliases.
structure Layout where
  a : Nat
  b : Nat
  c : Nat

def Layout.padded : Layout := ⟨2,6,10⟩
def Layout.compact : Layout := ⟨0,2,4⟩

structure Checked (g : Call) (s : Frame) (dst k : Nat) (layout : Layout := .padded) : Prop where
  first : Ends s (dst+2+layout.a) (k+g.a.lo) (k+g.a.hi)
  shared : Ends s (dst+2+layout.b) (k+g.b.lo) (k+g.b.hi)
  third : Ends s (dst+2+layout.c) (k+g.c.lo) (k+g.c.hi)

variable {ns : List Nat} {a : Roots} {b : Arg} {g : Call} {s t : Frame}
  {src dst site k r d l h : Nat} {xs : List Value}

theorem fits (small : k < 2^64) : Ty.usize.Fits k := by
  change (0 : Int) ≤ k ∧ (k : Int) ≤ 18446744073709551615
  omega

theorem copied (slot : s src = some (.num .usize k)) :
    operand s (.copy src) = some (.num .usize k,s) := by
  simp [operand,readSlot,slot,Value.num,Value.allowed,guard]

theorem compute (loc : Site) (idx : s src = some (.num .usize k))
    (safe : k+d < 2^64) :
    execute loc s (.bind dst (.binary .add (.copy src) (.const (.num .usize d)))) =
      .ok (setSlot s dst (some (.num .usize (k+d : Nat)))) := by
  have arg : operand s (.const (.num .usize d)) = some (.num .usize d,s) := by
    simp [operand,Value.num,Value.literal,fits (show d < 2^64 by omega)]
  simp only [execute,eval,copied idx,arg,need,Bind.bind,Except.bind]
  change (do
    let (x,t) ← (do
      let n ← checked loc .usize ((k : Int) + d)
      pure (Value.scalar n,s))
    pure (setSlot t dst (some x))) = _
  rw [← Int.natCast_add,checked,if_pos (fits safe)]
  rfl

theorem copied_range (loc : Site) (lo : s dst = some (.num .usize l))
    (hi : s (dst+1) = some (.num .usize h)) (root : s r = some (.array xs))
    (live : Bytes xs) (order : l < h) (bound : h ≤ xs.length) :
    execute loc s (.range ⟨r,[]⟩ (.copy dst) (.copy (dst+1)) (dst+2) (dst+3)) =
      .ok (setSlot (setSlot s (dst+2) (some (.num .usize l))) (dst+3) (some (.num .usize h))) := by
  have read : readView s ⟨r,[]⟩ = some ⟨.array xs,some⟩ := by
    simp [readView,view,root,descend,Value.allowed,allowed_all_iff.mpr (live.live .read)]
  simp only [execute,copied lo,copied hi,Bind.bind,Except.bind,need,Value.num,read,Value.elems]
  rw [if_neg (by simp),if_neg (by omega)]
  rfl

theorem Arg.check_ok (site : Nat) (base : State ns s a) (idx : s src = some (.num .usize k))
    (early : src < dst) (far : ns.length ≤ dst) (tiny : ∀ n ∈ ns, n ≤ 65535)
    (ord : b.Bounded ns.length) (fit : b.Fits ns k) :
    ∃ t, b.check site src dst s = some t ∧ State ns t a ∧
      Ends t (dst+2) (k+b.lo) (k+b.hi) ∧ Delta ns.length dst (dst+4) s t := by
  let t := setSlot s dst (some (.num .usize (k+b.lo : Nat)))
  let u := setSlot t (dst+1) (some (.num .usize (k+b.hi : Nat)))
  let v := setSlot u (dst+2) (some (.num .usize (k+b.lo : Nat)))
  let w := setSlot v (dst+3) (some (.num .usize (k+b.hi : Nat)))
  have bound := size_small tiny b.root
  obtain ⟨lo,hi⟩ := fit
  have sl : k+b.lo < 2^64 := by omega
  have sh : k+b.hi < 2^64 := by omega
  have tu : State ns u a := (base.slot _ far).slot _ (by omega)
  have step₁ := compute (dst := dst) ⟨6,site⟩ idx sl
  have step₂ := compute (dst := dst+1) (d := b.hi) (s := t) ⟨6,site+1⟩
    ((slot_frame _ _ (Nat.ne_of_lt early)).trans idx) sh
  have step₃ := copied_range (s := u) (dst := dst) (l := k+b.lo) (h := k+b.hi) ⟨6,site+2⟩
    ((slot_frame t _ (show dst ≠ dst+1 by omega)).trans (if_pos rfl)) (if_pos rfl) (tu.root _ ord.1)
    (base.typed _ ord.1) (by omega) (by rwa [base.len _ ord.1])
  refine ⟨w,?_,(tu.slot _ (by omega)).slot _ (by omega),?_,?_⟩
  · unfold t at step₂
    unfold u t at step₃
    simp only [Arg.check,step₁,step₂,step₃,Except.toOption,Bind.bind,Option.bind]
    rfl
  · simp [Ends,index,w,v,setSlot,Value.num,fits sl,fits sh,guard,-Int.natCast_add]
  · exact (Delta.slot s _ (by omega) (by omega)).trans ((Delta.slot t _ (by omega) (by omega)).trans
      ((Delta.slot u _ (by omega) (by omega)).trans (Delta.slot v _ (by omega) (by omega))))

theorem Call.ranges_ok (site : Nat) (base : State ns s a) (idx : s src = some (.num .usize k))
    (early : src < dst) (far : ns.length ≤ src) (tiny : ∀ n ∈ ns, n ≤ 65535)
    (ord : g.Bounded ns.length) (fit : g.Fits ns k) :
    ∃ u, g.ranges site src dst s = some u ∧ State ns u a ∧ Checked g u dst k ∧
      Delta ns.length (dst+2) (dst+14) s u := by
  obtain ⟨p,r₁,b₁,e₁,f₁⟩ := Arg.check_ok (dst := dst+2) (site+2) base idx
    (by omega) (by omega) tiny ord.1 fit.1
  have ip := (f₁.off _ far (by omega)).trans idx
  obtain ⟨q,r₂,b₂,e₂,f₂⟩ := Arg.check_ok (dst := dst+6) (site+5) b₁ ip
    (by omega) (by omega) tiny ord.2.1 fit.2.1
  have iq := (f₂.off _ far (by omega)).trans ip
  obtain ⟨u,r₃,b₃,e₃,f₃⟩ := Arg.check_ok (dst := dst+10) (site+8) b₂ iq
    (by omega) (by omega) tiny ord.2.2.1 fit.2.2
  have f : Delta ns.length (dst+6) (dst+14) p u :=
    (f₂.widen (by omega) (by omega)).trans (f₃.widen (by omega) (by omega))
  exact ⟨u,by simp [ranges,r₁,r₂,r₃],b₃,
    ⟨e₁.agree (f.off _ (by omega) (by omega)) (f.off _ (by omega) (by omega)),
     e₂.agree (f₃.off _ (by omega) (by omega)) (f₃.off _ (by omega) (by omega)),e₃⟩,
    (f₁.widen (by omega) (by omega)).trans (f.widen (by omega) (by omega))⟩

end Makoto.S1.Forest
