import DispatchRunSchedule
import SignedSliceSyntax

/-! A loop selects a runtime coefficient by its formal parameter slot.
Each signed partial sum is checked and converted back to usize before
a guard, mixed call or nested loop may use it. -/
namespace Makoto.S1.Blend
open SignedSlice (Bounds)

inductive Code where
  | done
  | call (g : Forest.Call) (rest : Code)
  | loop (second : Bool) (cap f : Nat) (body rest : Code)
  | branch (root offset threshold : Nat) (yes no rest : Code)
  deriving DecidableEq

structure Shape where
  sizes : List Nat
  l : Nat
  m : Nat
  low : Nat
  factors : List Bounds
  code : Code
  posts : List (Nat × Nat)

def Code.slots : Code → Nat
  | .done => 0
  | .call _ more => 14 + more.slots
  | .loop _ _ _ body more => 8 + body.slots + more.slots
  | .branch _ _ _ y z more => 4 + y.slots + z.slots + more.slots

def Code.sites : Code → Nat
  | .done => 0
  | .call _ more => 12 + more.sites
  | .loop _ _ _ body more => 10 + body.sites + more.sites
  | .branch _ _ _ y z more => 5 + y.sites + z.sites + more.sites

def Code.writes (i : Nat) : Code → Bool
  | .done => false
  | .call g more => g.a.root == i || g.c.root == i || more.writes i
  | .loop _ _ _ body more => body.writes i || more.writes i
  | .branch _ _ _ y z more => y.writes i || z.writes i || more.writes i

def cuts (n : Nat) (c : Code) := (List.range n).filter fun i => c.writes i

theorem mem_cuts {n i : Nat} {c : Code} :
    i ∈ cuts n c ↔ i < n ∧ c.writes i = true := by simp [cuts]

theorem cuts_nodup (n : Nat) (c : Code) : (cuts n c).Nodup :=
  List.nodup_range.filter _

def Code.Bounded (n nf : Nat) : Code → Prop
  | .done => True
  | .call g more => g.Bounded n ∧ more.Bounded n nf
  | .loop _ cap f body more => cap < 2^64 ∧ f < nf ∧ body.Bounded n nf ∧ more.Bounded n nf
  | .branch r o t y z more => r < n ∧ o < 2^64 ∧ 0 < t ∧ t < 256 ∧
    y.Bounded n nf ∧ z.Bounded n nf ∧ more.Bounded n nf

def Shape.Bounded (q : Shape) :=
  (∀ n ∈ q.sizes, n ≤ 65535) ∧ q.l < 2^64 ∧ q.m < 2^64 ∧
  q.low ≤ q.l ∧ (∀ b ∈ q.factors, b.Ordered) ∧
  q.code.Bounded q.sizes.length q.factors.length ∧
  (∀ p ∈ q.posts, p.1 < q.sizes.length)

theorem Shape.post_roots {q : Shape} (h : q.Bounded) :
    ∀ p ∈ q.posts, p.1 < q.sizes.length := h.2.2.2.2.2.2

def seed (second : Bool) (i j : Nat) := if second then j else i

theorem fits_mono {g : Forest.Call} {ns : List Nat} {k m : Nat}
    (h : g.Fits ns m) (le : k ≤ m) : g.Fits ns k := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩ := h
  exact ⟨⟨a,by omega⟩,⟨c,by omega⟩,e,by omega⟩

instance decideBounded (n nf : Nat) : (c : Code) → Decidable (c.Bounded n nf)
  | .done => isTrue True.intro
  | .call _ more =>
    letI := decideBounded n nf more
    by rw [Code.Bounded]; infer_instance
  | .loop _ _ _ body more =>
    letI := decideBounded n nf body
    letI := decideBounded n nf more
    by rw [Code.Bounded]; infer_instance
  | .branch _ _ _ y z more =>
    letI := decideBounded n nf y
    letI := decideBounded n nf z
    letI := decideBounded n nf more
    by rw [Code.Bounded]; infer_instance

def Shape.factor (q : Shape) (f : Nat) := q.factors[f]?.getD (⟨0,0⟩ : Bounds)
def Shape.Input (q : Shape) (cs : Nat → Int) :=
  ∀ f, f < q.factors.length → (q.factor f).Has (cs f)

structure Band where
  lo : Nat
  hi : Nat

def Band.Has (u : Band) (k : Nat) := u.lo ≤ k ∧ k ≤ u.hi

def down (cap : Nat) (b : Bounds) := min 0 ((↑(cap-1) : Int)*b.lo)
def up (cap : Nat) (b : Bounds) := max 0 ((↑(cap-1) : Int)*b.hi)
def Band.next (u : Band) (cap : Nat) (b : Bounds) : Band :=
  ⟨(↑u.lo + down cap b).toNat,(↑u.hi + up cap b).toNat⟩

def Band.Fits (u : Band) (cap : Nat) (b : Bounds) :=
  SignedScale.Word (cap-1 : Nat) ∧ SignedScale.Word (down cap b) ∧ SignedScale.Word (up cap b) ∧
  0 ≤ ↑u.lo + down cap b ∧ ↑u.hi + up cap b ≤ 9223372036854775807

def index (k n : Nat) (c : Int) := ((k : Int)+↑n*c).toNat

theorem Band.eval {u : Band} {cap k n : Nat} {b : Bounds} {c : Int}
    (ok : u.Fits cap b) (parent : u.Has k) (count : n < cap) (factor : b.Has c) :
    SignedScale.Word k ∧ SignedScale.Word n ∧ SignedScale.Word (↑n*c) ∧
    SignedScale.Word (↑k+↑n*c) ∧ 0 ≤ ↑k+↑n*c ∧ (u.next cap b).Has (index k n c) := by
  have lim : (n : Int) ≤ ↑(cap-1) := by omega
  have lo := SignedSlice.span (Int.natCast_nonneg n) lim b.lo
  have hi := SignedSlice.span (Int.natCast_nonneg n) lim b.hi
  rw [Int.mul_zero,Int.mul_comm b.lo (n : Int),Int.mul_comm b.lo] at lo
  rw [Int.mul_zero,Int.mul_comm b.hi (n : Int),Int.mul_comm b.hi] at hi
  have l := Int.mul_le_mul_of_nonneg_left factor.2.1 (Int.natCast_nonneg n)
  have h := Int.mul_le_mul_of_nonneg_left factor.2.2 (Int.natCast_nonneg n)
  unfold Fits down up SignedScale.Word at ok
  unfold Has at parent
  simp only [SignedScale.Word,Has,next,index,down,up]
  omega

structure Test where
  r : Nat
  o : Nat
  t : Nat
  side : Bool

-- Only facts about the same root and offset restrict the next test.
def allows (hist : List Test) (r o t : Nat) (y : Bool) : Bool :=
  hist.all fun p => p.r != r || p.o != o || p.side == y ||
    if y then p.t < t else t < p.t

-- A continuation uses its enclosing index. Retain tests only on
-- roots that keep their version across the whole preceding piece.
def retain (hist : List Test) (writes : Nat → Bool) :=
  hist.filter (fun p => !(writes p.r))

def Code.Accept (q : Shape) (u : Band) (hist : List Test) : Code → Prop
  | .done => True
  | .call g more => g.Fits q.sizes u.hi ∧
    more.Accept q u (retain hist (fun r => g.a.root == r || g.c.root == r))
  | .loop b cap f body more =>
    seed b q.l q.m ≤ cap ∧
    (0 < cap → u.Fits cap (q.factor f) ∧ body.Accept q (u.next cap (q.factor f)) []) ∧
    more.Accept q u (retain hist body.writes)
  | .branch r o t y z more =>
    u.hi + o < Forest.size q.sizes r ∧
    (allows hist r o t true = true → y.Accept q u (⟨r,o,t,true⟩::hist)) ∧
    (allows hist r o t false = true → z.Accept q u (⟨r,o,t,false⟩::hist)) ∧
    more.Accept q u (retain hist (fun j => y.writes j || z.writes j))

def Shape.Safe (q : Shape) := q.code.Accept q ⟨q.low,q.l⟩ []
def Shape.PostsOK (q : Shape) := ∀ p ∈ q.posts, Forest.size q.sizes p.1 = p.2

instance decideAccept (q : Shape) (u : Band) (hist : List Test) :
    (c : Code) → Decidable (c.Accept q u hist)
  | .done => isTrue True.intro
  | .call g more =>
    letI := decideAccept q u (retain hist (fun r => g.a.root == r || g.c.root == r)) more
    by rw [Code.Accept]; infer_instance
  | .loop _ cap f body more =>
    letI := decideAccept q (u.next cap (q.factor f)) [] body
    letI := decideAccept q u (retain hist body.writes) more
    by rw [Code.Accept]; unfold Band.Fits; infer_instance
  | .branch r o t y z more =>
    letI := decideAccept q u (⟨r,o,t,true⟩::hist) y
    letI := decideAccept q u (⟨r,o,t,false⟩::hist) z
    letI := decideAccept q u (retain hist (fun j => y.writes j || z.writes j)) more
    by rw [Code.Accept]; infer_instance

instance (q : Shape) : Decidable q.Bounded := by
  unfold Shape.Bounded Bounds.Ordered
  infer_instance
instance (q : Shape) : Decidable q.Safe := by unfold Shape.Safe; infer_instance
instance (q : Shape) : Decidable q.PostsOK := by unfold Shape.PostsOK; infer_instance

theorem allows_of {hist : List Test} {r o t : Nat} {y : Bool} {v : Int}
    (prev : ∀ p ∈ hist, p.r = r → p.o = o → decide (v < p.t) = p.side)
    (current : decide (v < t) = y) : allows hist r o t y = true := by
  apply List.all_eq_true.mpr
  intro p hp
  by_cases root : p.r = r
  · by_cases offset : p.o = o
    · have old := prev p hp root offset
      simp only [← old,← current]
      by_cases a : v < ↑p.t <;> by_cases b : v < ↑t <;> simp [a,b,root,offset] <;> omega
    simp [offset]
  simp [root]

def Seen (hist : List Test) (k : Nat) (a : Forest.Roots) :=
  ∀ p ∈ hist, Dispatch.takeYes p.r p.o p.t k a = p.side

theorem Seen.after {hist : List Test} {k : Nat} {a b : Forest.Roots} {writes : Nat → Bool}
    (pre : Seen hist k a) (off : ∀ r, writes r = false → b r = a r) :
    Seen (retain hist writes) k b := by
  intro p hp
  obtain ⟨mem,skip⟩ := List.mem_filter.mp hp
  simpa only [Dispatch.takeYes,off p.r (by simpa using skip)] using pre p mem

theorem allows_ok {hist : List Test} {k r o t : Nat} {a : Forest.Roots} {y : Bool}
    (seen : Seen hist k a) (eq : Dispatch.takeYes r o t k a = y) :
    allows hist r o t y = true := by
  by_cases yes : ∃ x, (a r)[k+o]? = some (.scalar (.num .u8 x))
  · obtain ⟨v,hv⟩ := yes
    apply allows_of (v := v)
    · intro p hp root offset
      simpa only [Dispatch.takeYes,root,offset,hv] using seen p hp
    simpa only [Dispatch.takeYes,hv] using eq
  have no (z : Nat) : Dispatch.takeYes r o z k a = false := by
    unfold Dispatch.takeYes
    split
    · exact (yes ⟨_,by assumption⟩).elim
    rfl
  apply List.all_eq_true.mpr
  intro p hp
  by_cases same : p.r = r ∧ p.o = o
  · have hside := seen p hp
    rw [same.1,same.2,no] at hside
    simp [← hside,← eq,no]
  simp only [Bool.or_eq_true,bne_iff_ne]
  by_cases root : p.r = r
  · exact Or.inl (Or.inl (Or.inr (fun h' => same ⟨root,h'⟩)))
  exact Or.inl (Or.inl (Or.inl root))

end Makoto.S1.Blend
