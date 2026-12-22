import HeapReadback

/-!
Interleaved reservations of an arbitrary family of vectors on the process
heap. Owners can have different element types, encodings and capacities.
One oracle supplies all allocation outcomes in execution order.

The allocator premise covers the *whole* new byte range, including spare
capacity. The old block is still allocated when the helper allocates its
replacement. A released block is free to be reused by another owner.
Generations are logical names scoped to an owner. This model assumes
disjoint allocation, copy and free semantics. It does not derive those
properties from C or enforce provenance on raw machine pointers.
-/
namespace Makoto.S1.Heap.Reservation.Owners
open NativeProof
open NativeProof.ByteReserve (Block Word)

structure Layout where
  Elem : Type
  encode : Elem → List UInt8
  values : List Elem
  len : Word
  stride : Word

structure Vector where
  active : Bool
  cap : Word
  storage : Storage

structure State (ι : Type) where
  atOwner : ι → Vector
  cursor : Nat

inductive Operation where
  | reserve (q : Request)
  | release

structure Event (ι : Type) where
  owner : ι
  op : Operation

variable {ι : Type} {layout : ι → Layout} {o : Oracle}
  {s t : State ι} {e : Event ι} {i j : ι}

/-- Full physical range including padding. The empty range has no bytes,
even if its pointer carries a sentinel. -/
def Span (b : Storage) (a : Nat) : Prop :=
  ∃ p, b.block.ptr = some p ∧ p ≤ a ∧ a < p + b.block.bytes.length

def Placed (p size : Nat) : Prop := 0 < p ∧ p + size ≤ 2^64

def Bounded (b : Storage) : Prop :=
  ∀ p, b.block.ptr = some p → 0 < b.block.bytes.length → Placed p b.block.bytes.length

def State.view (s : State ι) (i : ι) : Live :=
  ⟨(s.atOwner i).cap, (s.atOwner i).storage, s.cursor⟩

def Layout.ValidAt (d : Layout) (x : Live) : Prop := Valid d.encode d.values d.len d.stride x

structure Safe (layout : ι → Layout) (s : State ι) : Prop where
  live : ∀ i, (s.atOwner i).active = true → (layout i).ValidAt (s.view i)
  closed : ∀ i, (s.atOwner i).active = false → (s.atOwner i).storage.block = ⟨none,0,[]⟩
  bound : ∀ i, Bounded (s.atOwner i).storage
  apart : ∀ i j, i ≠ j → ∀ a, Span (s.atOwner i).storage a → ¬ Span (s.atOwner j).storage a

/-- Only granted requests have to supply a new range. No candidate
address is inspected on a fit, an arithmetic refusal or a denial. -/
def Fresh (s : State ι) (p size : Nat) : Prop :=
  Placed p size ∧ ∀ i a, p ≤ a → a < p + size → ¬ Span (s.atOwner i).storage a

structure Allowed (layout : ι → Layout) (o : Oracle) (s : State ι) (e : Event ι) : Prop where
  active : (s.atOwner e.owner).active = true
  grant : match e.op with
    | .release => True
    | .reserve q =>
      let d := layout e.owner
      ∀ k, WideReserve.nativePlan d.len (s.atOwner e.owner).cap q.count d.stride = .request k →
        o s.cursor = true → Fresh s q.address (k * d.stride.toNat)

/-- A physical access requires a current logical generation and an
in-range byte. Its address is the actual 64-bit sum. -/
def Access (s : State ι) (i : ι) (g offset : Nat) (a : Word) : Prop :=
  let b := (s.atOwner i).storage
  ∃ p, b.block.ptr = some p ∧ permits b g offset ∧
    a = BitVec.ofNat 64 p + BitVec.ofNat 64 offset

variable [DecidableEq ι]

def State.put (s : State ι) (i : ι) (v : Vector) (cursor : Nat) : State ι :=
  ⟨fun j => if j = i then v else s.atOwner j, cursor⟩

def advance (layout : ι → Layout) (o : Oracle) (s : State ι) (e : Event ι) : State ι :=
  match e.op with
  | .release => s.put e.owner ⟨false,0,release (s.atOwner e.owner).storage⟩ s.cursor
  | .reserve q =>
    let d := layout e.owner
    let y := perform d.len d.stride o (s.view e.owner) q
    s.put e.owner ⟨true,y.cap,y.storage⟩ y.cursor

private theorem target (s : State ι) (i : ι) (v : Vector) (k : Nat) :
    (s.put i v k).atOwner i = v := if_pos rfl

theorem unchanged (layout : ι → Layout) (o : Oracle) (s : State ι)
    (other : i ≠ e.owner) :
    (advance layout o s e).atOwner i = s.atOwner i := by
  unfold advance
  cases e.op <;> exact if_neg other

private theorem same (s : State ι) (i : ι) (k : Nat) :
    s.put i (s.atOwner i) k = ⟨s.atOwner,k⟩ := by
  unfold State.put
  congr 1
  funext j
  split
  · next h => rw [h]
  · rfl

theorem noAttempt {q : Request} (active : (s.atOwner i).active = true)
    (plan : let d := layout i
            let p := WideReserve.nativePlan d.len (s.atOwner i).cap q.count d.stride
            p = .fits ∨ p = .refuse) :
    advance layout o s ⟨i,.reserve q⟩ = s := by
  dsimp only at plan
  rcases plan with h | h <;>
    simp only [advance,perform,outcome,WideReserve.reserve,grow,State.view,h,
      BitVec.ofNat_toNat,BitVec.setWidth_eq,Nat.add_zero] <;>
    rw [← active] <;> exact same s i s.cursor

theorem denied {q : Request} {k : Nat}
    (active : (s.atOwner i).active = true)
    (plan : WideReserve.nativePlan (layout i).len (s.atOwner i).cap q.count
      (layout i).stride = .request k) (no : o s.cursor = false) :
    advance layout o s ⟨i,.reserve q⟩ = ⟨s.atOwner,s.cursor+1⟩ := by
  simp only [advance,perform,outcome,WideReserve.reserve,grow,State.view,plan,no,
    Bool.false_eq_true,if_false,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [← active]
  exact same s i _

/-- An actual replacement occupies exactly the range requested of the
allocator. This also proves disjointness from the target's old block. -/
theorem outside (h : Safe layout s) (ok : Allowed layout o s e) :
    let b := (advance layout o s e).atOwner e.owner
    b.storage = (s.atOwner e.owner).storage ∨
      (Bounded b.storage ∧ ∀ j a, Span b.storage a → ¬ Span (s.atOwner j).storage a) := by
  have active := ok.active
  have grant := ok.grant
  have valid := h.live e.owner active
  let x := s.view e.owner
  let d := layout e.owner
  unfold advance
  cases op : e.op with
  | release =>
    exact .inr (by simp [target,Bounded,Span,release])
  | reserve q =>
    rw [op] at grant
    simp only [target,perform,grow]
    cases hp : WideReserve.nativePlan d.len x.cap q.count d.stride with
    | fits => exact .inl rfl
    | refuse => exact .inl rfl
    | request k =>
      cases yes : o x.cursor with
      | false => exact .inl rfl
      | true =>
        have fresh := grant k hp yes
        obtain ⟨rep,_⟩ := changed valid.ordered valid.positive valid.rep hp q.address
        let b := replace x.storage (BitVec.ofNat 64 k * d.stride).toNat q.address
        have size : b.block.bytes.length = k*d.stride.toNat := rep.reserved
        have ptr : b.block.ptr = some q.address := rfl
        right
        change Bounded b ∧ ∀ j a, Span b a → ¬ Span (s.atOwner j).storage a
        constructor
        · intro p seen _
          rw [ptr,Option.some.injEq] at seen
          rw [← seen,size]
          exact fresh.1
        · rintro j a ⟨p,seen,lo,hi⟩
          rw [ptr,Option.some.injEq] at seen
          subst p
          rw [size] at hi
          exact fresh.2 j a lo hi

theorem separated (h : Safe layout s) (ok : Allowed layout o s e) (ne : i ≠ j)
    (a : Nat) : let t := advance layout o s e
    Span (t.atOwner i).storage a → ¬ Span (t.atOwner j).storage a := by
  intro t left right
  by_cases hi : i = e.owner
  · subst i
    rw [show t.atOwner j = _ from unchanged layout o s (Ne.symm ne)] at right
    rcases outside h ok with same | fresh
    · rw [same] at left; exact h.apart _ _ ne a left right
    · exact fresh.2 j a left right
  · rw [show t.atOwner i = _ from unchanged layout o s hi] at left
    by_cases hj : j = e.owner
    · subst j
      rcases outside h ok with same | fresh
      · rw [same] at right; exact h.apart _ _ ne a left right
      · exact fresh.2 i a right left
    · rw [show t.atOwner j = _ from unchanged layout o s hj] at right
      exact h.apart _ _ ne a left right

structure Progress (layout : ι → Layout) (s t : State ι) : Prop where
  safe : Safe layout t
  epochs : ∀ i, (s.atOwner i).storage.generation ≤ (t.atOwner i).storage.generation
  active : ∀ i, (t.atOwner i).active = true → (s.atOwner i).active = true

theorem stepSafe (h : Safe layout s) (ok : Allowed layout o s e) :
    Progress layout s (advance layout o s e) := by
  have valid := h.live e.owner ok.active
  refine ⟨⟨?_,?_,?_,fun _ _ ne a => separated h ok ne a⟩,?_,?_⟩
  · intro k
    by_cases atTarget : k = e.owner
    · subst k
      unfold advance
      cases e.op with
      | release => simp [target]
      | reserve q =>
        simp only [target,State.view]
        intro _
        exact (next valid q o).1
    · simp only [State.view,unchanged layout o s atTarget]
      intro live
      obtain ⟨len,ordered,pos,rep⟩ := h.live k live
      exact ⟨len,ordered,pos,rep⟩
  · intro k
    by_cases atTarget : k = e.owner
    · subst k
      unfold advance
      cases e.op <;> simp [target,release]
    · rw [unchanged layout o s atTarget]
      exact h.closed k
  · intro k
    by_cases atTarget : k = e.owner
    · subst k
      rcases outside h ok with same | fresh
      · rw [same]; exact h.bound _
      · exact fresh.1
    · rw [unchanged layout o s atTarget]
      exact h.bound _
  · intro k
    by_cases atTarget : k = e.owner
    · subst k
      unfold advance
      cases e.op with
      | release => simp [target,release]
      | reserve q =>
        rw [target]
        exact (next valid q o).2
    · rw [unchanged layout o s atTarget]
      exact Nat.le_refl _
  · intro k
    by_cases atTarget : k = e.owner
    · subst k; exact fun _ => ok.active
    · rw [unchanged layout o s atTarget]; exact id

/-- Every prefix must respect the allocation premise against the blocks
that are live at that instant. The oracle itself never changes. -/
inductive Runs (layout : ι → Layout) (o : Oracle) :
    State ι → List (Event ι) → State ι → Prop
  | nil (s : State ι) : Runs layout o s [] s
  | cons {s t : State ι} {e : Event ι} {es : List (Event ι)} : Allowed layout o s e →
      Runs layout o (advance layout o s e) es t → Runs layout o s (e::es) t

variable {es : List (Event ι)}

theorem historySafe (h : Safe layout s) (path : Runs layout o s es t) :
    Progress layout s t := by
  induction path with
  | nil => exact ⟨h,fun _ => Nat.le_refl _,fun _ => id⟩
  | cons ok _ ih =>
    have first := stepSafe h ok
    have later := ih first.safe
    exact ⟨later.safe,fun k => Nat.le_trans (first.epochs k) (later.epochs k),
      fun k live => first.active k (later.active k live)⟩

/-- Reallocation retires the old owner's generation forever, even after
the same numeric address is recycled. -/
theorem retired (h : Safe layout s) (ok : Allowed layout o s e)
    (grew : Changed (s.atOwner e.owner).storage
      ((advance layout o s e).atOwner e.owner).storage)
    (rest : Runs layout o (advance layout o s e) es t) (n : Nat) (a : Word) :
    ¬ Access t e.owner (s.atOwner e.owner).storage.generation n a := by
  have le := (historySafe (stepSafe h ok).safe rest).epochs e.owner
  rw [grew.epoch] at le
  rintro ⟨_,_,allowed,_⟩
  exact Nat.ne_of_lt le allowed.1

/-- Release is terminal for that owner. A different owner may obtain a
new grant covering the freed bytes without reviving any of these rights. -/
theorem afterRelease (h : Safe layout s) (active : (s.atOwner i).active = true)
    (rest : Runs layout o (advance layout o s ⟨i,.release⟩) es t) :
    (t.atOwner i).active = false ∧ ∀ g n a, ¬ Access t i g n a := by
  have ok : Allowed layout o s ⟨i,.release⟩ := ⟨active,True.intro⟩
  have p := historySafe (stepSafe h ok).safe rest
  have gone : (t.atOwner i).active = false := by
    cases live : (t.atOwner i).active with
    | false => rfl
    | true =>
      have bad := p.active i live
      simp [advance,target] at bad
  refine ⟨gone,?_⟩
  rintro g n a ⟨_,ptr,_,_⟩
  rw [p.safe.closed i gone] at ptr
  contradiction

/-- The physical sum cannot wrap, so a machine address can also be used
to identify an offset in its owner's mathematical interval. -/
private theorem address {g n p : Nat} {a : Word} {b : Storage}
    (bound : Bounded b) (ptr : b.block.ptr = some p) (allowed : permits b g n)
    (bits : a = BitVec.ofNat 64 p + BitVec.ofNat 64 n) :
    a.toNat = p+n ∧ Span b a.toNat := by
  have lt := allowed.2
  have top := (bound p ptr (by omega)).2
  have sum : a.toNat = p+n := by
    rw [bits,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show p < 2^64 by omega),Nat.mod_eq_of_lt (show n < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  exact ⟨sum,p,ptr,by omega,by omega⟩

theorem exclusive (h : Safe layout s) (path : Runs layout o s es t)
    {g h' m n : Nat} {a : Word} (left : Access t i g m a) (right : Access t j h' n a) :
    i = j ∧ g = h' ∧ m = n := by
  have safe := (historySafe h path).safe
  obtain ⟨p,ptr,old,bits⟩ := left
  obtain ⟨q,ptr',other,bits'⟩ := right
  obtain ⟨eq,span⟩ := address (safe.bound i) ptr old bits
  obtain ⟨eq',span'⟩ := address (safe.bound j) ptr' other bits'
  have same : i = j := by
    by_cases yes : i = j
    · exact yes
    · exact False.elim (safe.apart _ _ yes _ span span')
  subst j
  rw [ptr,Option.some.injEq] at ptr'
  exact ⟨rfl,old.1.trans other.1.symm,by omega⟩

theorem reads (h : Safe layout s) (path : Runs layout o s es t)
    (live : (t.atOwner i).active = true)
    (width : ∀ v, ((layout i).encode v).length = (layout i).stride.toNat)
    {j : Nat} {v : (layout i).Elem} (found : (layout i).values[j]? = some v) :
    let d := (layout i).stride.toNat
    let b := (t.atOwner i).storage
    (b.block.bytes.drop (j*d)).take d = (layout i).encode v ∧
      ∀ k, k < d → ∃ a, Access t i b.generation (j*d+k) a := by
  have valid := (historySafe h path).safe.live i live
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp found
  refine ⟨readSlot valid.rep width found,?_⟩
  intro k hk
  have yes := fits valid.rep lt hk
  cases ptr : (t.view i).storage.block.ptr with
  | none =>
    have empty := valid.rep.valid.2.2 ptr
    exact False.elim (Nat.not_lt_zero _ (empty ▸ yes.2))
  | some p => exact ⟨_,p,ptr,yes,rfl⟩

end Makoto.S1.Heap.Reservation.Owners
