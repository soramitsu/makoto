import HeapTransient

/-! Lossless replay of guard repetitions across multiple Sail steps.
Each allocator action, borrow boundary and initialization remains an
individual event in the short history. A repeated *read guard* may be
stored in a tree between two identical observations. Both endpoints
must have the same allocation IDs, addresses, dimensions and contents
of the guard record. A single ID has one contiguous lifetime. This says
nothing about equality of the underlying memory contents. -/
namespace NiuePay.HeapPrefix
open HeapTransient HeapLayout
set_option autoImplicit false
set_option maxHeartbeats 4000000

structure Wire where
  length : Nat
  count : Nat
  nodes : Nat → Nat
  chunks : Nat → Nat

structure Node where
  width : Nat
  lo : Nat
  hi : Nat
  left : Nat
  right : Nat

def node (w : Wire) (i : Nat) : Node :=
  let v := w.nodes i
  ⟨small v 0,small v 16,small v 32,small v 48,small v 64⟩

def offset (h : History) (w : Wire) (i : Nat) :=
  if i < h.length then w.chunks i % (2^32) else w.length

def extra (w : Wire) (i : Nat) := small (w.chunks i) 32

def validNode (h : History) (w : Wire) (i : Nat) : Bool :=
  let c := node w i
  let l := node w c.left
  let r := node w c.right
  let a := event h c.lo
  decide (0 < c.width ∧ c.lo ≤ c.hi ∧ c.hi < h.length ∧
    if c.width = 1 then (a.op = 2 ∨ a.op = 4) ∧ a = event h c.hi
    else c.left < i ∧ c.right < i ∧ c.width = l.width + r.width ∧
      l.lo ≤ c.lo ∧ r.lo ≤ c.lo ∧ c.hi ≤ l.hi ∧ c.hi ≤ r.hi)

def validChunk (h : History) (w : Wire) (i : Nat) : Bool :=
  let k := extra w i
  let n := node w (k-1)
  let a := offset h w i
  let b := offset h w (i+1)
  decide (a < b ∧ if k = 0 then b = a+1 else
    k-1 < w.count ∧ b = a+1+n.width ∧ n.lo ≤ i ∧ i+1 ≤ n.hi ∧ (event h i).op ≠ 5)

def valid (h : History) (w : Wire) :=
  decide (offset h w 0 = 0) && all (validNode h w) w.count && all (validChunk h w) h.length

/-- A raw wire event has a unique containing chunk. Its first event
is the anchor. Subsequent events refer to a guard tree. -/
def At (h : History) (w : Wire) (r i : Nat) :=
  i < h.length ∧ offset h w i ≤ r ∧ r < offset h w (i+1)

def tick (h : History) (w : Wire) (r i : Nat) :=
  if r = offset h w i then i else i+1

def lookup (w : Wire) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, i, j =>
    let c := node w i
    let l := node w c.left
    if c.width = 1 then c.lo else
      if j < l.width then lookup w fuel c.left j else lookup w fuel c.right (j-l.width)

def observed (h : History) (w : Wire) (r i : Nat) : Event :=
  if r = offset h w i then event h i else
    event h (lookup w (extra w i) (extra w i-1) (r-offset h w i-1))

variable {h : History} {w : Wire} {i j k r s t : Nat}

private theorem chunk (ok : valid h w = true) (hi : i < h.length) :
    validChunk h w i = true :=
  every (Bool.and_eq_true_iff.mp ok).2 hi

private theorem step (ok : valid h w = true) (hi : i < h.length) :
    offset h w i < offset h w (i+1) := (of_decide_eq_true (chunk ok hi)).1

theorem ordered (ok : valid h w = true) (ij : i < j) (hj : j ≤ h.length) :
    offset h w i < offset h w j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have nx := step ok (show j < h.length by omega)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ij) with eq | lt
    · exact eq ▸ nx
    · exact Nat.lt_trans (ih lt (by omega)) nx

theorem covers (ok : valid h w = true) (hr : r < w.length) :
    ∃ i, At h w r i := by
  have start := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have go (n : Nat) (hn : n ≤ h.length) (lt : r < offset h w n) : ∃ i, At h w r i := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases earlier : r < offset h w n
      · exact ih (by omega) earlier
      · exact ⟨n,hn,by omega,lt⟩
  exact go h.length (Nat.le_refl _) (by simpa [offset] using hr)

theorem monotone (ok : valid h w = true) (a : At h w r i) (b : At h w s j) (rs : r ≤ s) :
    i ≤ j := by
  obtain ⟨hi,li,_⟩ := a
  obtain ⟨_,_,uj⟩ := b
  by_cases lt : j+1 < i
  · have f := ordered ok lt (Nat.le_of_lt hi)
    omega
  · by_cases eq : j+1 = i
    · rw [eq] at uj
      omega
    · omega

theorem unique (ok : valid h w = true) (a : At h w r i) (b : At h w r j) : i = j :=
  Nat.le_antisymm (monotone ok a b (Nat.le_refl _)) (monotone ok b a (Nat.le_refl _))

/-- Every decoded leaf has valid matching endpoints around the supplied
clock. Decreasing child indices suffice for termination of the decoder. -/
private theorem tree (ok : valid h w = true) (fuel : Nat) (enough : i < fuel)
    (hi : i < w.count) (within : j < (node w i).width)
    (lo : (node w i).lo ≤ t) (up : t ≤ (node w i).hi) :
    let a := lookup w fuel i j
    ∃ b, a ≤ t ∧ t ≤ b ∧ b < h.length ∧ event h a = event h b ∧
      ((event h a).op = 2 ∨ (event h a).op = 4) := by
  induction fuel generalizing i j with
  | zero => omega
  | succ fuel ih =>
    have good := every (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2 hi
    obtain ⟨_,_,bound,shape⟩ := of_decide_eq_true good
    simp only [lookup]
    by_cases leaf : (node w i).width = 1
    · rw [if_pos leaf] at shape ⊢
      exact ⟨_,lo,up,bound,shape.2,shape.1⟩
    · rw [if_neg leaf] at shape ⊢
      obtain ⟨l,r,sz,ll,rl,lh,rh⟩ := shape
      split
      · exact ih (by omega) (Nat.lt_trans l hi) (by assumption)
          (Nat.le_trans ll lo) (Nat.le_trans up lh)
      · exact ih (by omega) (Nat.lt_trans r hi) (by omega)
          (Nat.le_trans rl lo) (Nat.le_trans up rh)

theorem repeatGuard (ok : valid h w = true) (a : At h w r i) (tail : r ≠ offset h w i) :
    let e := observed h w r i
    (e.op = 2 ∨ e.op = 4) ∧
      ∃ x y, x ≤ i+1 ∧ i+1 ≤ y ∧ y < h.length ∧ event h x = e ∧ event h y = e := by
  obtain ⟨hi,lo,up⟩ := a
  obtain ⟨_,shape⟩ := of_decide_eq_true (chunk ok hi)
  by_cases empty : extra w i = 0
  · rw [if_pos empty] at shape
    omega
  rw [if_neg empty] at shape
  obtain ⟨inside,width,left,right,_⟩ := shape
  obtain ⟨b,l,u,bound,eq,op⟩ := tree (j := r-offset h w i-1) ok (extra w i)
    (by omega) inside (by omega) (by omega) right
  simp only [observed, if_neg tail]
  exact ⟨op,_,b,l,u,bound,rfl,eq.symm⟩

theorem bracket (ok : valid h w = true) (a : At h w r i) :
    let u := tick h w r i
    let e := observed h w r i
    ∃ x y, x ≤ u ∧ u ≤ y ∧ y < h.length ∧ event h x = e ∧ event h y = e := by
  by_cases eq : r = offset h w i
  · simp only [observed, tick, if_pos eq]
    exact ⟨i,i,Nat.le_refl _,Nat.le_refl _,a.1,rfl,rfl⟩
  · unfold tick
    rw [if_neg eq]
    exact (repeatGuard ok a eq).2

theorem between {id p n : Nat} (safe : acceptTrace h = true)
    (left : Permit h i id p n) (right : Permit h j id p n) (lo : i ≤ t) (up : t ≤ j) :
    Permit h t id p n := by
  obtain ⟨x,hx,l,hid,rest⟩ := left
  obtain ⟨y,hy,u,eq,_⟩ := right
  rw [← HeapTransient.unique safe hx hy (hid.trans eq.symm)] at u
  exact ⟨x,hx,⟨Nat.le_trans l.1 lo,Nat.lt_of_le_of_lt up u.2⟩,hid,rest⟩


/-- All indexed slots, including a guard stored in the middle of a
repeated sequence, are in a live reservation at that exact tick. -/
theorem vector (safe : acceptTrace h = true) (ok : valid h w = true) (a : At h w r i)
    (op : (observed h w r i).op = 2) :
    let e := observed h w r i
    Permit h (tick h w r i) e.id (e.base + e.c*e.b) e.b := by
  obtain ⟨x,y,lo,up,bound,l,u⟩ := bracket ok a
  have left := (HeapTransient.vector safe (Nat.lt_of_le_of_lt (Nat.le_trans lo up) bound)
    (by rw [l,op])).1
  have right := (HeapTransient.vector safe bound (by rw [u,op])).1
  rw [l] at left
  rw [u] at right
  exact between safe left right lo up

theorem header (safe : acceptTrace h = true) (ok : valid h w = true) (a : At h w r i)
    (op : (observed h w r i).op = 3 ∨ (observed h w r i).op = 4) :
    let e := observed h w r i
    Permit h (tick h w r i) e.id e.base 16 ∧ e.base % 8 = 0 := by
  obtain ⟨x,y,lo,up,bound,l,u⟩ := bracket ok a
  have left := HeapTransient.header safe (Nat.lt_of_le_of_lt (Nat.le_trans lo up) bound)
    (by rw [l]; exact op)
  have right := HeapTransient.header safe bound (by rw [u]; exact op)
  dsimp only at left right
  rw [l] at left
  rw [u] at right
  exact ⟨between safe left.1 right.1 lo up,left.2.2⟩

theorem limb (safe : acceptTrace h = true) (ok : valid h w = true) (a : At h w r i)
    (op : (observed h w r i).op = 4)
    (within : k < (BitVec.ofNat 32 (observed h w r i).b).toInt.natAbs) :
    let e := observed h w r i
    Permit h (tick h w r i) e.c (e.d + k*8) 8 ∧ e.c ≠ e.id ∧ e.d % 8 = 0 := by
  obtain ⟨x,y,lo,up,bound,l,u⟩ := bracket ok a
  have left := HeapTransient.limb (k := k) safe (Nat.lt_of_le_of_lt (Nat.le_trans lo up) bound)
    (by rw [l,op]) (by rw [l]; exact within)
  have right := HeapTransient.limb (k := k) safe bound (by rw [u,op]) (by rw [u]; exact within)
  dsimp only at left right
  rw [l] at left
  rw [u] at right
  exact ⟨between safe left.1 right.1 lo up,left.2⟩

theorem sentinel (safe : acceptTrace h = true) (ok : valid h w = true) (a : At h w r i)
    (op : (observed h w r i).op = 4) (zero : (observed h w r i).a = 0) :
    let e := observed h w r i
    e.c = 0 ∧ e.d = 0 ∧ (BitVec.ofNat 32 e.b).toInt.natAbs = 0 := by
  obtain ⟨_,_,_,_,bound,_,u⟩ := bracket ok a
  have result := HeapTransient.sentinel safe bound (by rw [u,op]) (by rw [u,zero])
  dsimp only at result
  rw [u] at result
  exact result

theorem retirement (safe : acceptTrace h = true) (ok : valid h w = true)
    (a : At h w r i) (b : At h w s j) (lt : r < s)
    (op : (observed h w r i).op = 1 ∨ (observed h w r i).op = 5) (p n : Nat) :
    ¬ Permit h (tick h w s j) (observed h w r i).id p n := by
  have eq : r = offset h w i := by
    apply Classical.byContradiction
    intro ne
    have f := (repeatGuard ok a ne).1
    omega
  simp only [observed,if_pos eq] at op ⊢
  have le := monotone ok a b (Nat.le_of_lt lt)
  apply expired safe a.1 op
  unfold tick
  split
  · by_cases same : i = j
    · subst j
      omega
    · omega
  · omega

theorem resize (safe : acceptTrace h = true) (ok : valid h w = true)
    (a : At h w r i) (op : (observed h w r i).op = 5) :
    let old := observed h w r i
    let fresh := observed h w (r+1) (i+1)
    At h w (r+1) (i+1) ∧ fresh.op = 6 ∧ old.id ≠ fresh.id ∧
      (∀ p n, ¬ Permit h (i+1) old.id p n ∧ ¬ Permit h (i+1) fresh.id p n) ∧
      Permit h (i+2) fresh.id fresh.base fresh.size := by
  have eq : r = offset h w i := by
    apply Classical.byContradiction
    intro ne
    have f := (repeatGuard ok a ne).1
    omega
  simp only [observed,if_pos eq] at op
  obtain ⟨_,shape⟩ := of_decide_eq_true (chunk ok a.1)
  have next : r+1 = offset h w (i+1) := by
    split at shape
    · omega
    · exact False.elim (shape.2.2.2.2 op)
  have lt := ((of_decide_eq_true (recorded safe a.1)).2.2.2.2.1 op).1
  have earlier := step ok lt
  simp only [observed,if_pos eq,if_pos next]
  exact ⟨⟨lt,by omega,by omega⟩,HeapTransient.resize safe a.1 op⟩

#print axioms ordered
#print axioms covers
#print axioms monotone
#print axioms unique
#print axioms repeatGuard
#print axioms bracket
#print axioms between
#print axioms vector
#print axioms header
#print axioms limb
#print axioms sentinel
#print axioms retirement
#print axioms resize
end NiuePay.HeapPrefix
