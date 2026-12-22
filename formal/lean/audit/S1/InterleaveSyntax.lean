import ForestSyntax

/-! Every loop introduces a fresh local index, leaving its parent's index
available to the continuation. Nonnegative scaling and constant offsets
make the upper endpoint attainable at the largest permitted operands. -/
namespace Makoto.S1.Interleave

inductive Code where
  | done
  | call (g : Forest.Call) (rest : Code)
  | loop (second : Bool) (cap : Nat) (accumulate : Bool) (body rest : Code)
  deriving DecidableEq

structure Shape where
  sizes : List Nat
  l : Nat
  m : Nat
  maxScale : Nat
  code : Code
  posts : List (Nat × Nat)
  deriving DecidableEq

def Code.slots : Code → Nat
  | .done => 0
  | .call _ more => 14 + more.slots
  | .loop _ _ acc body more => 4 + acc.toNat + body.slots + more.slots

def Code.sites : Code → Nat
  | .done => 0
  | .call _ more => 12 + more.sites
  | .loop _ _ acc body more => 6 + acc.toNat + body.sites + more.sites

def Code.writes (i : Nat) : Code → Bool
  | .done => false
  | .call g more => g.a.root == i || g.c.root == i || more.writes i
  | .loop _ _ _ body more => body.writes i || more.writes i

def cuts (n : Nat) (c : Code) := (List.range n).filter fun i => c.writes i

theorem mem_cuts {n i : Nat} {c : Code} :
    i ∈ cuts n c ↔ i < n ∧ c.writes i = true := by simp [cuts]

theorem cuts_nodup (n : Nat) (c : Code) : (cuts n c).Nodup :=
  List.nodup_range.filter _

def Code.Bounded (n : Nat) : Code → Prop
  | .done => True
  | .call g more => g.Bounded n ∧ more.Bounded n
  | .loop _ cap _ body more => cap < 2^64 ∧ body.Bounded n ∧ more.Bounded n

def Shape.Bounded (q : Shape) :=
  (∀ n ∈ q.sizes, n ≤ 65535) ∧ q.l < 2^64 ∧ q.m < 2^64 ∧
  q.maxScale < 2^64 ∧ q.code.Bounded q.sizes.length ∧
  (∀ p ∈ q.posts, p.1 < q.sizes.length)

theorem Shape.post_roots {q : Shape} (h : q.Bounded) :
    ∀ p ∈ q.posts, p.1 < q.sizes.length := h.2.2.2.2.2

def seed (second : Bool) (i j : Nat) := if second then j else i

def indexOf (acc : Bool) (parent product : Nat) :=
  if acc then parent + product else product

theorem index_mono (acc : Bool) {i j k m : Nat} (parent : i ≤ j) (product : k ≤ m) :
    indexOf acc i k ≤ indexOf acc j m := by unfold indexOf; split <;> omega

theorem product_le (acc : Bool) (i k : Nat) : k ≤ indexOf acc i k := by
  unfold indexOf; split <;> omega

def Code.Accept (q : Shape) (limit : Nat) : Code → Prop
  | .done => True
  | .call g more => g.Fits q.sizes limit ∧ more.Accept q limit
  | .loop b cap acc body more =>
    seed b q.l q.m ≤ cap ∧
    (0 < cap → indexOf acc limit ((cap-1)*q.maxScale) < 2^64 ∧
      body.Accept q (indexOf acc limit ((cap-1)*q.maxScale))) ∧
    more.Accept q limit

theorem fits_mono {g : Forest.Call} {ns : List Nat} {k m : Nat}
    (h : g.Fits ns m) (le : k ≤ m) : g.Fits ns k := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩ := h
  exact ⟨⟨a,by omega⟩,⟨c,by omega⟩,e,by omega⟩

def Shape.Safe (q : Shape) := q.code.Accept q q.l
def Shape.PostsOK (q : Shape) := ∀ p ∈ q.posts, Forest.size q.sizes p.1 = p.2

instance decideBounded (n : Nat) : (c : Code) → Decidable (c.Bounded n)
  | .done => isTrue True.intro
  | .call _ more =>
    letI := decideBounded n more
    by rw [Code.Bounded]; infer_instance
  | .loop _ _ _ body more =>
    letI := decideBounded n body
    letI := decideBounded n more
    by rw [Code.Bounded]; infer_instance

instance decideAccept (q : Shape) (limit : Nat) : (c : Code) → Decidable (c.Accept q limit)
  | .done => isTrue True.intro
  | .call _ more =>
    letI := decideAccept q limit more
    by rw [Code.Accept]; infer_instance
  | .loop _ cap acc body more =>
    letI := decideAccept q (indexOf acc limit ((cap-1)*q.maxScale)) body
    letI := decideAccept q limit more
    by rw [Code.Accept]; infer_instance

instance (q : Shape) : Decidable q.Bounded := by unfold Shape.Bounded; infer_instance
instance (q : Shape) : Decidable q.Safe := by unfold Shape.Safe; infer_instance
instance (q : Shape) : Decidable q.PostsOK := by unfold Shape.PostsOK; infer_instance

end Makoto.S1.Interleave
