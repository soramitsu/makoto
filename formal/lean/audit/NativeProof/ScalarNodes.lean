import audit.NativeProof.ScalarTerms

namespace NativeProof.ScalarNodes
open ScalarSource

inductive Node (A : Type) where
  | literal (b : Bool) | atom (a : A) | neg (i : Nat) | binary (k : Bin) (i j : Nat)
inductive Choice (A : Type) where | keep (i : Nat) | node (n : Node A)

def truth : Bin → Bool → Bool → Bool
  | .conj,x,y => x && y | .disj,x,y => x || y | .equiv,x,y => x == y

def meaning (atom : A → Bool) (m : Nat → Bool) : Node A → Bool
  | .literal b => b | .atom a => atom a | .neg i => !m i | .binary k i j => truth k (m i) (m j)

def result (atom : A → Bool) (m : Nat → Bool) : Choice A → Bool
  | .keep i => m i | .node n => meaning atom m n

def negate (get : Nat → Node A) (a : Nat) : Choice A :=
  match get a with
  | .literal b => .node (.literal (!b))
  | .neg inner => .keep inner
  | _ => .node (.neg a)

def opposite : Node A → Nat → Bool | .neg a,b => a==b | _,_ => false

def known (get : Nat → Node A) (a b : Nat) : Option (Bool × Nat) :=
  match get a, get b with
  | .literal v,_ => some (v,b) | _,.literal v => some (v,a) | _,_ => none

def fromConstant (get : Nat → Node A) (k : Bin) (v : Bool) (other : Nat) : Choice A :=
  let equal := k == equalTag
  let decisive := k == decisiveTag
  if !v && equal then negate get other else if equal || v != decisive then .keep other else .node (.literal v)

def simplified (get : Nat → Node A) (k : Bin) (a b : Nat) : Choice A :=
  let equal := k == equalTag
  let decisive := k == decisiveTag
  if a=b then if !equal then .keep a else .node (.literal true)
  else if opposite (get a) b || opposite (get b) a then .node (.literal decisive)
  else match known get a b with
    | some (v,i) => fromConstant get k v i
    | none => .node (.binary k a b)

theorem negate_sound (get : Nat → Node A) (atom : A → Bool) (m : Nat → Bool) (a : Nat)
    (h : m a=meaning atom m (get a)) : result atom m (negate get a) = !m a := by
  cases n : get a <;> simp_all [result,negate,meaning]

private theorem inverse (get : Nat → Node A) (atom : A → Bool) (m : Nat → Bool) (a b : Nat)
    (correct : m a=meaning atom m (get a)) (op : opposite (get a) b) : m a = !m b := by
  cases n : get a <;> simp_all [opposite,meaning]

private theorem from_constant (get : Nat → Node A) (atom : A → Bool) (m : Nat → Bool)
    (k : Bin) (v : Bool) (i : Nat) (h : m i=meaning atom m (get i)) :
    result atom m (fromConstant get k v i) = truth k v (m i) := by
  have hn := negate_sound get atom m i h
  cases v <;> cases k <;> simp [fromConstant,truth,result,meaning,equalTag,decisiveTag] at *
  all_goals exact hn

private theorem known_true (get : Nat → Node A) (atom : A → Bool) (m : Nat → Bool) (a b : Nat)
    (ha : m a=meaning atom m (get a)) (hb : m b=meaning atom m (get b))
    (v : Bool) (i : Nat) (found : known get a b=some (v,i)) :
    (m a=v ∧ i=b) ∨ (m b=v ∧ i=a) := by
  cases na : get a <;> cases nb : get b <;> simp_all [known,meaning]

theorem simplified_sound (get : Nat → Node A) (atom : A → Bool) (m : Nat → Bool)
    (a b : Nat) (k : Bin) (correct : ∀ j, m j=meaning atom m (get j)) :
    result atom m (simplified get k a b) = truth k (m a) (m b) := by
  by_cases same : a=b
  · subst b; cases k <;> cases va : m a <;> simp [simplified,result,meaning,truth,va,equalTag]
  by_cases opp : (opposite (get a) b || opposite (get b) a) = true
  · have flip : m a = !m b := by
      have z : opposite (get a) b=true ∨ opposite (get b) a=true := by simpa using opp
      rcases z with left | right
      · exact inverse _ _ _ a b (correct _) left
      · have h := inverse _ _ _ b a (correct _) right; cases xa : m a <;> simp [xa] at h ⊢ <;> simp [h]
    simp only [simplified,if_neg same,if_pos opp]
    cases k <;> rw [flip] <;> cases m b <;> rfl
  simp only [simplified,if_neg same,if_neg opp]
  cases found : known get a b with
  | none => rfl
  | some pair =>
    obtain ⟨v,i⟩ := pair
    obtain ⟨mv,rfl⟩ | ⟨mv,rfl⟩ := known_true get atom m a b (correct a) (correct b) v i found
    · rw [from_constant get atom m k v i (correct _),mv]
    · rw [from_constant get atom m k v i (correct i),mv]
      cases k <;> cases v <;> cases m i <;> rfl

def refs : Node A → List Nat
  | .neg i => [i] | .binary _ i j => [i,j] | _ => []
def valid (atom : A → Bool) (m : Nat → Bool) (g : List (Node A)) :=
  ∀ i n, g[i]? = some n → m i = meaning atom m n

def lookup (g : List (Node A)) (m : Nat → Bool) (i : Nat) := g[i]?.getD (.literal (m i))

theorem lookup_correct (atom : A → Bool) (m : Nat → Bool) (g : List (Node A)) (h : valid atom m g)
    (i : Nat) : m i = meaning atom m (lookup g m i) := by
  cases found : g[i]? with
  | none => simp [lookup,found,meaning]
  | some node => simpa [lookup,found] using h i node found

private theorem same_children (atom : A → Bool) (m m' : Nat → Bool) (n : Node A)
    (h : ∀ i ∈ refs n, m' i=m i) : meaning atom m' n = meaning atom m n := by
  cases n <;> simp_all [meaning,refs]

/-- Appending a node with backwards edges preserves every previously built
gate and extends its interpretation to the fresh position. An intern hit
uses the existing index only if it indexes that same structural node. -/
theorem append_sound (atom : A → Bool) (m : Nat → Bool) (g : List (Node A)) (new : Node A)
    (initial : valid atom m g)
    (past : ∀ (i : Nat) (n : Node A), g[i]?=some n → ∀ j ∈ refs n, j<g.length)
    (fresh : ∀ j ∈ refs new, j<g.length) :
    ∃ m', valid atom m' (g++[new]) ∧ (∀ i, i<g.length → m' i=m i) ∧ m' g.length=meaning atom m new ∧
      (∀ i, g.length<i → m' i=m i) := by
  let next := fun i => if i=g.length then meaning atom m new else m i
  have unchanged : ∀ i, i<g.length → next i=m i := by intro i hi; simp [next]; omega
  refine ⟨next,?_,unchanged,by simp [next],by intro i hi; simp [next,Nat.ne_of_gt hi]⟩
  intro i n atIndex
  by_cases old : i<g.length
  · rw [List.getElem?_append_left old] at atIndex
    rw [unchanged i old, initial i n atIndex]
    exact (same_children atom m next n (fun j h => unchanged j (past i n atIndex j h))).symm
  · rw [List.getElem?_append_right (by omega)] at atIndex
    cases d : i-g.length with
    | zero =>
      have eq : i=g.length := by omega
      simp [d] at atIndex
      subst n; subst i
      simpa [next] using (same_children atom m next new (fun j h => unchanged j (fresh _ h))).symm
    | succ k => simp [d] at atIndex

theorem intern_hit (atom : A → Bool) (m : Nat → Bool) (g : List (Node A)) (h : valid atom m g)
    (i : Nat) (wanted : Node A) (entry : g[i]?=some wanted) : m i=meaning atom m wanted := h i wanted entry

/-- The global valuation delivered by the constructor supplies the three
port values consumed by the proved production worklist. -/
theorem binary_gate (atom : A → Bool) (m : Nat → Bool) (g : List (Node A)) (h : valid atom m g)
    (i a b : Nat) (k : Bin) (entry : g[i]? = some (.binary k a b)) :
    Worklist.Models m ⟨(match k with | .conj => .conj | .disj => .disj | .equiv => .iff), ⟨i,a,b⟩⟩ := by
  have e := h _ _ entry
  cases k <;> simp_all [Worklist.Models,Worklist.relation,meaning,truth]

/-- A decisive-tag mutation turns a disjunction of complementary ports
into false. These are the tags extracted from the changed Rust constructor. -/
theorem complement_mutant : (.disj == changedDecisive) = false ∧
    (.disj == decisiveTag) = true ∧ truth .disj true false = true := by decide

end NativeProof.ScalarNodes
