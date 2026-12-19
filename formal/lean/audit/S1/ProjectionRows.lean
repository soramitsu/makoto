import ProjectionProof

/-! Normal forms of the actual range hypotheses. The initial and returned
arrays use the sequence operations in the rules-2 prelude. -/
namespace Makoto.S1.Projection

set_option maxHeartbeats 3000000

abbrev Bytes := List Int

def BytesOK (xs : Bytes) := ∀ j : Int, 0 ≤ j → j < xs.length → Word 8 (Makoto.Seq.get xs j)
def Slice (xs : Bytes) := Word 64 (↑xs.length) ∧ BytesOK xs
def Array (n : Nat) (xs : Bytes) := xs.length = n ∧ BytesOK xs

theorem elements_iff (ρ : Env) (a : E .bytes) (n : E .int)
    (size : n.eval ρ 0 = Makoto.Seq.len (a.eval ρ 0 : Bytes))
    (stable : ∀ j, a.eval ρ j = a.eval ρ 0)
    (constant : ∀ j, n.eval ρ j = n.eval ρ 0) :
    (elements a n).eval ρ 0 ↔ BytesOK (a.eval ρ 0) := by
  simp only [elements,word,E.eval,BytesOK,Word]
  exact forall_congr' (fun j => by rw [stable j,constant j,size]; rfl)

theorem slice_iff (ρ : Env) (i : Nat) :
    (sliceWF (.bv i)).eval ρ 0 ↔ Slice (ρ.lists i) := by
  have hv : (elements (.bv i) (.len (.bv i))).eval ρ 0 ↔ BytesOK (ρ.lists i) :=
    elements_iff ρ (.bv i) (.len (.bv i)) rfl (fun _ => rfl) (fun _ => rfl)
  simp only [sliceWF,E.eval,hv,Slice,Word,Makoto.Seq.len,and_assoc]
  rfl

theorem array_iff (ρ : Env) (n : Nat) : (arrayWF n).eval ρ 0 ↔ Array n (ρ.lists 0) := by
  have eq : (E.eq (.len (.bv 0)) (.num n)).eval ρ 0 ↔ (ρ.lists 0).length = n := by
    change (↑(ρ.lists 0).length : Int) = ↑n ↔ _
    exact Int.ofNat_inj
  rw [arrayWF,E.eval,eq]
  exact and_congr_right fun len => elements_iff _ _ _
    (by simp [E.eval,Makoto.Seq.len,len]) (fun _ => rfl) (fun _ => rfl)

def Endpoints (ρ : Env) (k a b : Nat) :=
  ρ.ints k = ↑a ∧ Word 64 (ρ.ints k) ∧ ρ.ints (k+1) = ↑b ∧ Word 64 (ρ.ints (k+1)) ∧
    ρ.ints k ≤ ρ.ints (k+1) ∧ ρ.ints (k+1) ≤ (ρ.lists 0).length

theorem holds_ends (ρ : Env) (k a b : Nat) : Holds ρ (ends k a b) ↔ Endpoints ρ k a b := by
  simp only [ends,holds_cons,holds_nil,word_iff,E.eval,and_true,Endpoints,Makoto.Seq.len]

theorem holds_append {ρ : Env} {a b : List (E .prop)} :
    Holds ρ (a ++ b) ↔ Holds ρ a ∧ Holds ρ b := by simp [Holds,or_imp,forall_and]

def Ranges.Init (r : Ranges) (ρ : Env) := Array r.n (ρ.lists 0)
def Ranges.First (r : Ranges) (ρ : Env) := r.Init ρ ∧ Endpoints ρ 1 r.lo₁ r.hi₁
def Ranges.Ready (r : Ranges) (ρ : Env) := r.First ρ ∧ Endpoints ρ 3 r.lo₂ r.hi₂
def Inputs (ρ : Env) := Slice (ρ.lists 0) ∧ Slice (ρ.lists 1) ∧
    (ρ.lists 0).length > (0 : Int) ∧ (ρ.lists 1).length > (0 : Int)

def Ranges.Stored (r : Ranges) (ρ : Env) :=
  Inputs ρ ∧ ρ.ints 2 = ↑r.i ∧ Word 64 (ρ.ints 2) ∧ ρ.ints 2 < (ρ.lists 0).length ∧
    ρ.lists 3 = Makoto.Seq.update (ρ.lists 0) (ρ.ints 2) (↑r.x) ∧ Slice (ρ.lists 3)

def part (ρ : Env) (i : Nat) := V2.list_slice (ρ.lists 0) (ρ.ints i) (ρ.ints (i+1))
def joined (ρ : Env) := V2.list_splice
  (V2.list_splice (ρ.lists 0) (ρ.ints 1) (ρ.ints 2) (ρ.lists 5)) (ρ.ints 3) (ρ.ints 4) (ρ.lists 6)

def Ranges.Final (r : Ranges) (ρ : Env) :=
  r.Ready ρ ∧ Slice (ρ.lists 5) ∧ ((ρ.lists 5).length : Int) = ↑(part ρ 1).length ∧
    Slice (ρ.lists 6) ∧ ((ρ.lists 6).length : Int) = ↑(part ρ 3).length ∧
    ((ρ.lists 5).length : Int) = ρ.ints 2 - ρ.ints 1 ∧
    ((ρ.lists 6).length : Int) = ρ.ints 4 - ρ.ints 3 ∧ ρ.lists 7 = joined ρ

def Ranges.Checks (r : Ranges) :=
  (∀ ρ, Inputs ρ → (r.i : Int) < (ρ.lists 0).length) ∧
  (∀ ρ, r.Stored ρ → (r.j : Int) < (ρ.lists 1).length) ∧
  (∀ ρ, r.Init ρ → (r.lo₁ : Int) ≤ r.hi₁) ∧
  (∀ ρ, r.Init ρ → (r.hi₁ : Int) ≤ (ρ.lists 0).length) ∧
  (∀ ρ, r.First ρ → (r.lo₂ : Int) ≤ r.hi₂) ∧
  (∀ ρ, r.First ρ → (r.hi₂ : Int) ≤ (ρ.lists 0).length) ∧
  (∀ ρ, r.Ready ρ → ρ.ints 1 = ρ.ints 2 ∨ ρ.ints 3 = ρ.ints 4 ∨
    ρ.ints 2 ≤ ρ.ints 3 ∨ ρ.ints 4 ≤ ρ.ints 1) ∧
  (∀ ρ, r.Ready ρ → (part ρ 1).length > (0 : Int)) ∧
  (∀ ρ, r.Ready ρ → (part ρ 3).length > (0 : Int)) ∧
  (∀ ρ, r.Final ρ → ((ρ.lists 7).length : Int) = ↑r.size)

theorem Ranges.iff_checks (r : Ranges) : Valid r.goals ↔ r.Checks := by
  simp only [goals,valid_cons,valid_nil,Row.valid,row,holds_append,holds_ends,holds_cons,holds_nil,
    word_iff,slice_iff,array_iff,window,separate,E.eval,Makoto.Seq.len,and_true]
  rfl

end Makoto.S1.Projection
