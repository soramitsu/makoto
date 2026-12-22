import ChainLocal

/-! Allocation uses the heap model and the actual option switch. Each
range check records the two endpoints of the view on its own root. -/
namespace Makoto.S1.Chain
open Loans

variable {s t : Frame} {g : Call} {a : Roots} {sizes : Nat → Nat} {x : Int}
  {src dst k h limit : Nat} {xs : List Value}

theorem State.agree (base : State sizes s a) (same : ∀ j, j < 3 → t j = s j) :
    State sizes t a :=
  ⟨fun i lt => (same i lt).trans (base.root i lt),base.size,base.live,base.copyable⟩

private theorem move_option (empty : s dst = none) {y : Option Value}
    (allowed : (Value.optional y).allowed .read = true) :
    operand (setSlot s dst (some (.optional y))) (.move dst) = some (.optional y,s) := by
  have clear : setSlot (setSlot s dst (some (.optional y))) dst none = s := by
    funext j
    by_cases h : j = dst <;> simp [setSlot,h,empty]
  have opt : setSlot s dst (some (.optional y)) dst = some (.optional y) := if_pos rfl
  simp [operand,readSlot,opt,allowed,guard,Value.mustCopy,clear]

private theorem install_box (empty : s (dst+1) = none) (v : Value) :
    Switch.install (.move dst) (.bind 1 [some (dst+1)]) (.optional (some v)) s =
      some (setSlot s (dst+1) (some v)) := by
  simp [Switch.install,Switch.targets,Switch.fields,Switch.bindFields]
  change (match s (dst+1) with | none => true | some old => old.allowed .copy) = true
  rw [empty]

theorem allocate_ok (slot : s 4 = some (.num .u8 x))
    (empty : s dst = none ∧ s (dst+1) = none) :
    allocate dst s true = some (true,setSlot s (dst+1) (some (.box (.num .u8 x)))) ∧
    allocate dst s false = some (false,s) := by
  have copy : operand s (.copy 4) = some (.num .u8 x,s) := by
    simp [operand,readSlot,slot,Value.num,Value.allowed,guard]
  have ok := move_option (y := some (.box (.num .u8 x))) empty.1 rfl
  have no := move_option (y := none) empty.1 rfl
  constructor
  · simp [allocate,copy,Heap.run,ok,Switch.acceptsPattern,Value.tag,install_box empty.2]
  · simp [allocate,copy,Heap.run,no,Switch.acceptsPattern,Value.tag,guard]
    rfl

def Ends (s : Frame) (dst k h : Nat) :=
  index s dst = some k ∧ index s (dst+1) = some h

structure Checked (g : Call) (s : Frame) (dst k : Nat) : Prop where
  left : Ends s (dst+2) k g.hiA
  shared : Ends s (dst+4) k g.hiB
  right : Ends s (dst+6) k g.hiC

theorem Ends.agree (ok : Ends s dst k h) (l : t dst = s dst) (r : t (dst+1) = s (dst+1)) :
    Ends t dst k h := by
  simpa only [Ends,index,l,r] using ok

private theorem fits (small : k < 2^64) : Ty.usize.Fits k := by
  change (0 : Int) ≤ k ∧ (k : Int) ≤ 18446744073709551615
  omega

private theorem check_ok {root : Nat} (site dst : Nat)
    (cursor : s src = some (.num .usize k)) (arr : s root = some (.array xs))
    (live : ∀ v ∈ xs, v.allowed .read = true)
    (order : k ≤ h) (stop : h ≤ xs.length) (small : h < 2^64) :
    ∃ t, checkRange site src dst root h s = some t ∧ Ends t dst k h ∧
      ∀ j, j < dst ∨ dst+2 ≤ j → t j = s j := by
  have lo : operand s (.copy src) = some (.num .usize k,s) := by
    simp [operand,readSlot,cursor,Value.num,Value.allowed,guard]
  have hi : operand s (.const (.num .usize h)) = some (.num .usize h,s) := by
    simp [operand,Value.num,Value.literal,fits small]
  have read : readView s ⟨root,[]⟩ = some ⟨.array xs,some⟩ := by
    simp [readView,view,arr,descend,Value.allowed,allowed_all_iff.mpr live]
  refine ⟨setSlot (setSlot s dst (some (.num .usize k))) (dst+1) (some (.num .usize h)),?_,?_,?_⟩
  · simp only [Value.num] at hi
    simp only [checkRange,execute,lo,hi,Bind.bind,Except.bind,need,Value.num,read,Value.elems]
    rw [if_neg (by simp),if_neg (by omega)]
    rfl
  · simp [Ends,index,setSlot,Value.num,fits small,fits (show k < 2^64 by omega),guard]
  · intro j off
    simp [setSlot,show j ≠ dst by omega,show j ≠ dst+1 by omega]

theorem Call.bounds_ok (site : Nat) (base : State sizes s a)
    (cursor : s src = some (.num .usize k)) (early : src < dst)
    (small : ∀ i, i < 3 → sizes i < 2^64) (ord : g.Ordered)
    (fit : g.Fits sizes limit) (inside : k < limit) :
    ∃ u, g.bounds site src dst s = some u ∧ Checked g u dst k ∧
      ∀ j, j < dst+2 ∨ dst+8 ≤ j → u j = s j := by
  obtain ⟨ha,hb,hc,_⟩ := ord
  obtain ⟨⟨al,ah⟩,⟨bl,bh⟩,⟨cl,ch⟩⟩ := fit
  obtain ⟨p,r1,ea,f1⟩ := check_ok (h := g.hiA) (site+2) (dst+2) cursor (base.root _ ha)
    (base.live _ ha) (by omega) (by rwa [base.size _ ha]) (Nat.lt_of_le_of_lt ah (small _ ha))
  obtain ⟨q,r2,eb,f2⟩ := check_ok (h := g.hiB) (site+3) (dst+4)
    ((f1 _ (by omega)).trans cursor) ((f1 _ (by omega)).trans (base.root _ hb))
    (base.live _ hb) (by omega) (by rwa [base.size _ hb]) (Nat.lt_of_le_of_lt bh (small _ hb))
  have early' (j : Nat) (lt : j < dst+2) : q j = s j :=
    (f2 _ (by omega)).trans (f1 _ (by omega))
  obtain ⟨r,r3,ec,f3⟩ := check_ok (h := g.hiC) (site+4) (dst+6)
    ((early' _ (by omega)).trans cursor) ((early' _ (by omega)).trans (base.root _ hc))
    (base.live _ hc) (by omega) (by rwa [base.size _ hc]) (Nat.lt_of_le_of_lt ch (small _ hc))
  have fixed (j : Nat) (lt : j < dst+4) : r j = p j :=
    (f3 _ (by omega)).trans (f2 _ (by omega))
  refine ⟨r,by simp [bounds,r1,r2,r3],⟨ea.agree (fixed _ (by omega)) (fixed _ (by omega)),
    eb.agree (f3 _ (by omega)) (f3 _ (by omega)),ec⟩,?_⟩
  intro j off
  rw [f3 _ (by omega),f2 _ (by omega),f1 _ (by omega)]

end Makoto.S1.Chain
