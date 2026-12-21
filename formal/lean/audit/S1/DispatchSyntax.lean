import ForestSyntax

/-! Branches read the live arrays. Call roles, loop seeds and guard
indices are independent at each site. A nontrivial byte threshold
admits both outcomes for an unconstrained cell. -/
namespace Makoto.S1.Dispatch

inductive Code where
  | done
  | call (g : Forest.Call) (rest : Code)
  | loop (second : Bool) (cap : Nat) (body rest : Code)
  | branch (root offset threshold : Nat) (yes no rest : Code)
  deriving DecidableEq

structure Shape where
  sizes : List Nat
  l : Nat
  m : Nat
  code : Code
  posts : List (Nat × Nat)
  deriving DecidableEq

def Code.slots : Code → Nat
  | .done => 0
  | .call _ more => 14 + more.slots
  | .loop _ _ body more => 3 + body.slots + more.slots
  | .branch _ _ _ y z more => 4 + y.slots + z.slots + more.slots

def Code.sites : Code → Nat
  | .done => 0
  | .call _ more => 12 + more.sites
  | .loop _ _ body more => 5 + body.sites + more.sites
  | .branch _ _ _ y z more => 5 + y.sites + z.sites + more.sites

def Code.writes (i : Nat) : Code → Bool
  | .done => false
  | .call g more => g.a.root == i || g.c.root == i || more.writes i
  | .loop _ _ body more => body.writes i || more.writes i
  | .branch _ _ _ y z more => y.writes i || z.writes i || more.writes i

def cuts (n : Nat) (c : Code) := (List.range n).filter fun i => c.writes i

theorem mem_cuts {n i : Nat} {c : Code} :
    i ∈ cuts n c ↔ i < n ∧ c.writes i = true := by simp [cuts]

theorem cuts_nodup (n : Nat) (c : Code) : (cuts n c).Nodup :=
  List.nodup_range.filter _

def Code.Bounded (n : Nat) : Code → Prop
  | .done => True
  | .call g more => g.Bounded n ∧ more.Bounded n
  | .loop _ cap body more => cap < 2^64 ∧ body.Bounded n ∧ more.Bounded n
  | .branch r o t y z more => r < n ∧ o < 2^64 ∧ 0 < t ∧ t < 256 ∧
    y.Bounded n ∧ z.Bounded n ∧ more.Bounded n

def Shape.Bounded (q : Shape) :=
  (∀ n ∈ q.sizes, n ≤ 65535) ∧ q.l < 2^64 ∧ q.m < 2^64 ∧
  q.code.Bounded q.sizes.length ∧
  (∀ p ∈ q.posts, p.1 < q.sizes.length)

theorem Shape.post_roots {q : Shape} (h : q.Bounded) :
    ∀ p ∈ q.posts, p.1 < q.sizes.length := h.2.2.2.2

def seed (second : Bool) (i j : Nat) := if second then j else i

def Code.Accept (q : Shape) (limit : Nat) : Code → Prop
  | .done => True
  | .call g more => g.Fits q.sizes limit ∧ more.Accept q limit
  | .loop b cap body more =>
    seed b q.l q.m ≤ cap ∧
    (0 < cap → body.Accept q (cap-1)) ∧ more.Accept q limit
  | .branch r o _ y z more =>
    limit + o < Forest.size q.sizes r ∧
    y.Accept q limit ∧ z.Accept q limit ∧ more.Accept q limit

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
  | .loop _ _ body more =>
    letI := decideBounded n body
    letI := decideBounded n more
    by rw [Code.Bounded]; infer_instance
  | .branch _ _ _ y z more =>
    letI := decideBounded n y
    letI := decideBounded n z
    letI := decideBounded n more
    by rw [Code.Bounded]; infer_instance

instance decideAccept (q : Shape) (limit : Nat) : (c : Code) → Decidable (c.Accept q limit)
  | .done => isTrue True.intro
  | .call _ more =>
    letI := decideAccept q limit more
    by rw [Code.Accept]; infer_instance
  | .loop _ cap body more =>
    letI := decideAccept q (cap-1) body
    letI := decideAccept q limit more
    by rw [Code.Accept]; infer_instance
  | .branch _ _ _ y z more =>
    letI := decideAccept q limit y
    letI := decideAccept q limit z
    letI := decideAccept q limit more
    by rw [Code.Accept]; infer_instance

instance (q : Shape) : Decidable q.Bounded := by unfold Shape.Bounded; infer_instance
instance (q : Shape) : Decidable q.Safe := by unfold Shape.Safe; infer_instance
instance (q : Shape) : Decidable q.PostsOK := by unfold Shape.PostsOK; infer_instance

end Makoto.S1.Dispatch
