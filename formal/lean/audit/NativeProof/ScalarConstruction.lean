import audit.NativeProof.ScalarNodes
import audit.NativeProof.PrefixStack

namespace NativeProof.ScalarConstruction
open ScalarNodes ScalarSource

abbrev Graph (A : Type) := List (Node A)

structure Good (atom : A → Bool) (m : Nat → Bool) (g : Graph A) : Prop where
  values : valid atom m g
  bounded : ∀ (i : Nat) (n : Node A), g[i]? = some n → ∀ j ∈ refs n, j < g.length
  outside : ∀ i, g.length ≤ i → m i=false

def get (g : Graph A) (i : Nat) : Node A := g[i]?.getD (.literal false)

private theorem get_correct (h : Good atom m g) (i : Nat) : m i=meaning atom m (get g i) := by
  cases found : g[i]? with
  | none =>
    have out := List.getElem?_eq_none_iff.mp found
    simpa [get,found,meaning] using h.outside i out
  | some n => simpa [get,found] using h.values i n found

def choose (g : Graph A) : Node A → Choice A
  | .neg i => negate (get g) i
  | .binary k i j => simplified (get g) k i j
  | n => .node n

private theorem choice_value {atom : A → Bool} (h : Good atom m g) (n : Node A) :
    result atom m (choose g n)=meaning atom m n := by
  cases n with
  | neg i => exact negate_sound _ _ _ _ (get_correct h i)
  | binary k i j => exact simplified_sound _ _ _ _ _ _ (get_correct h)
  | _ => rfl

/-- A returned index is either an earlier simplified child, a verified
structural cache hit, or the index of a newly appended node. -/
inductive Store {A : Type} : Graph A → Choice A → Graph A → Nat → Prop where
  | keep {g : Graph A} {i : Nat} (inRange : i<g.length) : Store g (.keep i) g i
  | hit {g : Graph A} {i : Nat} {n : Node A} (found : g[i]? = some n) : Store g (.node n) g i
  | fresh {n : Node A} {g : Graph A} (backwards : ∀ j ∈ refs n, j<g.length) : Store g (.node n) (g++[n]) g.length

abbrev Add (g : Graph A) (requested : Node A) (out : Graph A) (i : Nat) := Store g (choose g requested) out i

structure Extends (m m' : Nat → Bool) (n n' : Nat) : Prop where
  size : n≤n'
  old : ∀ i, i<n → m' i=m i

private theorem refl_ext (m : Nat → Bool) (n : Nat) : Extends m m n n := ⟨Nat.le_refl _,fun _ _ => rfl⟩
private theorem trans_ext (h₁ : Extends m₁ m₂ n₁ n₂) (h₂ : Extends m₂ m₃ n₂ n₃) : Extends m₁ m₃ n₁ n₃ :=
  ⟨Nat.le_trans h₁.size h₂.size,fun i hi => (h₂.old i (Nat.lt_of_lt_of_le hi h₁.size)).trans (h₁.old i hi)⟩

private theorem store_sound (initial : Good atom m g) (store : Store g c out i) :
    ∃ m', Good atom m' out ∧ Extends m m' g.length out.length ∧ i<out.length ∧ m' i=result atom m c := by
  cases store with
  | keep inRange => exact ⟨m,initial,refl_ext _ _,inRange,rfl⟩
  | hit found => exact ⟨m,initial,refl_ext _ _,(List.getElem?_eq_some_iff.mp found).choose,
                          initial.values _ _ found⟩
  | @fresh n g inRange =>
    obtain ⟨next,values,old,here,after⟩ := append_sound _ _ _ _ initial.values initial.bounded inRange
    have len : (g++[n]).length = g.length+1 := by simp
    refine ⟨next,⟨values,?_,?_⟩,⟨by omega,old⟩,by omega,here⟩
    · intro i node atIndex j member
      by_cases wasOld : i<g.length
      · rw [List.getElem?_append_left wasOld] at atIndex
        have hj := initial.bounded _ _ atIndex j member
        omega
      · rw [List.getElem?_append_right (by omega)] at atIndex
        cases diff : i-g.length with
        | zero => simp [diff] at atIndex; subst node; have := inRange j member; omega
        | succ k => simp [diff] at atIndex
    · intro i hi
      rw [after i (by omega)]
      exact initial.outside i (by omega)

theorem add_sound (initial : Good atom m g) (added : Add g n out i) :
    ∃ m', Good atom m' out ∧ Extends m m' g.length out.length ∧ i<out.length ∧ m' i=meaning atom m n := by
  obtain ⟨next,h,e,b,v⟩ := store_sound initial added
  exact ⟨next,h,e,b,v.trans (choice_value initial n)⟩

inductive Tree (A : Type) where
  | literal (b : Bool) | atom (a : A) | neg (t : Tree A) | binary (k : Bin) (p q : Tree A)

def eval (atom : A → Bool) : Tree A → Bool
  | .literal b => b | .atom a => atom a | .neg t => !eval atom t
  | .binary k p q => truth k (eval atom p) (eval atom q)

/-- Leaves may be replaced by a constant or a gcd-reduced row with the
same denotation. Every child must retain its denotation across both
recursive construction and structural interning. -/
inductive Build (atom : A → Bool) : Tree A → Graph A → Graph A → Nat → Prop where
  | literal (n : Add g (.literal b) out i) : Build atom (.literal b) g out i
  | atom (same : ∀ m, meaning atom m n=atom a) (leaf : Add g n out i) : Build atom (.atom a) g out i
  | neg (child : Build atom t g gs i) (n : Add gs (.neg i) out j) : Build atom (.neg t) g out j
  | binary (left : Build atom p g ga i) (right : Build atom q ga gb j)
      (n : Add gb (.binary k i j) out z) : Build atom (.binary k p q) g out z

theorem constructed (build : Build atom t g out i) (initial : Good atom m g) :
    ∃ m', Good atom m' out ∧ Extends m m' g.length out.length ∧ i<out.length ∧ m' i=eval atom t := by
  induction build generalizing m with
  | literal leaf => exact add_sound initial leaf
  | atom same leaf =>
    obtain ⟨ma,ha,ea,ia,va⟩ := add_sound initial leaf
    exact ⟨ma,ha,ea,ia,va.trans (same _)⟩
  | neg child leaf childIH =>
    obtain ⟨ma,ha,ea,ia,va⟩ := childIH initial
    obtain ⟨mb,hb,eb,ib,vb⟩ := add_sound ha leaf
    exact ⟨mb,hb,trans_ext ea eb,ib,by simpa [meaning,eval,va] using vb⟩
  | binary left right leaf leftIH rightIH =>
    obtain ⟨ma,ha,ea,ia,va⟩ := leftIH initial
    obtain ⟨mb,hb,eb,ib,vb⟩ := rightIH ha
    obtain ⟨mc,hc,ec,ic,vc⟩ := add_sound hb leaf
    exact ⟨mc,hc,trans_ext (trans_ext ea eb) ec,ic,by simpa [meaning,eval,eb.old _ ia,va,vb] using vc⟩

def tree : Formula → Tree Row
  | .constant b => .literal b | .atom r => .atom r | .neg p => .neg (tree p)
  | .both p q => .binary .conj (tree p) (tree q) | .either p q => .binary .disj (tree p) (tree q)
  | .iff p q => .binary .equiv (tree p) (tree q)

theorem tree_correct (f : Formula) (xs : List Int) : eval (fun r => decide (0≤value r xs)) (tree f)=f.truth xs := by
  induction f <;> simp_all [tree,eval,truth,Formula.truth]

open ScalarDag

abbrev nonnegative (xs : List Int) (r : Row) := decide (0 ≤ value r xs)

theorem constant_atom (r : Row) (xs : List Int) (zero : flat r xs.length = true)
    (added : Add g (.literal (decide (0 ≤ r 0))) out i) :
    Build (nonnegative xs) (.atom r) g out i := by
  exact .atom (fun _ => by simp [meaning,nonnegative,flat_value r xs zero]) added

theorem reduced_atom (xs a : List Int) (c : Int) (pos : 0 < (Lean.Omega.IntList.gcd a : Int))
    (added : Add g (.atom (Prefix.rowOf ((c/(Lean.Omega.IntList.gcd a : Int))::
      a.map (fun x => x.tdiv (Lean.Omega.IntList.gcd a : Int))))) out i) :
    Build (nonnegative xs) (.atom (Prefix.rowOf (c::a))) g out i := by
  exact .atom (fun _ => by simp [meaning,nonnegative,Prefix.gcd_normalization c a xs pos]) added

/-- Every typed scalar source valuation extends to the constructed graph.
The root agrees with the proposition and every gate satisfies its local
truth table, even when multiple source occurrences share indices. -/
theorem source_root (x : Expr) (env : Nat → Option DVal) (rho : Nat → Option SVal) (xs : List Int)
    (agree : ∀ j v, env j=some v → rho j=some (denote xs v))
    (translated : compile xs.length env x=some (.prop f))
    (built : Build (fun r => decide (0≤value r xs)) (tree f) [] g i) :
    ∃ m, valid (fun r => decide (0≤value r xs)) m g ∧ i<g.length ∧ evaluate rho x=some (.prop (m i)) := by
  obtain ⟨m,h,_,inRange,root⟩ := constructed built (m := fun _ => false)
    ⟨by simp [valid],by simp,by simp⟩
  exact ⟨m,h.values,inRange,by simpa [denote,root,tree_correct] using expression _ _ _ _ agree translated⟩


/-- A gate identifier must resolve to the graph node with those ports.
Leaf ports are irrelevant to the corresponding worklist truth relation. -/
def gateOf (i : Nat) : Node A → Worklist.Gate Nat
  | .literal _ => ⟨.leaf,⟨i,i,i⟩⟩ | .atom _ => ⟨.atom,⟨i,i,i⟩⟩
  | .neg a => ⟨.neg,⟨i,a,a⟩⟩
  | .binary k a b => ⟨(match k with | .conj => .conj | .disj => .disj | .equiv => .iff),⟨i,a,b⟩⟩

def matchesGraph (g : Graph Row) : Prefix.Plan Nat → Prop
  | .halt _ | .fail => True
  | .atom i r next => g[i]?=some (.atom r) ∧ matchesGraph g next
  | .gate gate next => (∃ n, g[gate.ids.root]?=some n ∧ gate=gateOf gate.ids.root n) ∧ matchesGraph g next
  | .fork _ _ left right => matchesGraph g left ∧ matchesGraph g right

theorem plan_agrees (xs : List Int) (g : Graph Row) (m : Nat → Bool)
    (h : valid (fun r => decide (0≤value r xs)) m g) (p : Prefix.Plan Nat) (matched : matchesGraph g p) :
    Prefix.Interprets m xs p := by
  induction p with
  | halt | fail => trivial
  | atom i r next ih => exact ⟨h _ _ matched.1,ih matched.2⟩
  | fork _ _ _ _ a b => exact ⟨a matched.1,b matched.2⟩
  | gate gate next ih =>
    obtain ⟨⟨n,atRoot,eqn⟩,tail⟩ := matched
    refine ⟨?_,ih tail⟩
    let i := gate.ids.root
    have ok := h i n atRoot
    change Worklist.Models m gate
    rw [eqn]
    cases n with
    | literal | atom => rfl
    | neg j => simpa [Worklist.Models,Worklist.relation,gateOf,meaning,i] using ok
    | binary k a b => cases k <;> simpa [gateOf,Worklist.Models,Worklist.relation,meaning,truth,i] using ok

/-- Compile the conclusion first and the hypothesis second into the same
DAG. Reuse at either root, a drained prefix plan, and successful limb
checks of all the emitted matrices prove the original scalar implication. -/
theorem optimized_implication (premise claim : Expr) (env : Nat → Option DVal)
    (rho : Nat → Option SVal) (xs : List Int)
    (agree : ∀ j v, env j=some v → rho j=some (denote xs v))
    (cp : compile xs.length env premise=some (.prop p)) (cq : compile xs.length env claim=some (.prop q))
    (first : Build (fun r => decide (0≤value r xs)) (tree q) [] g₁ qi)
    (second : Build (fun r => decide (0≤value r xs)) (tree p) g₁ g pi)
    (plan : Prefix.Plan Nat) (matched : matchesGraph g plan)
    (replayed : Prefix.expansion [(pi,true),(qi,false)] plan = some out)
    (certified : ∀ rows ∈ out, ∃ w, Limbs.limbCertifies rows w xs.length = true)
    (assumed : evaluate rho premise=some (.prop true)) : evaluate rho claim = some (.prop true) := by
  have full := expression _ _ _ _ agree cq
  cases truthQ : q.truth xs with
  | true => simpa [denote,truthQ] using full
  | false =>
    obtain ⟨m₁,h₁,_,inRange,valQ⟩ := constructed first (m := fun _ => false)
      ⟨by simp [valid],by simp,by simp⟩
    obtain ⟨m,h,ext,_,valP⟩ := constructed second h₁
    have no : m qi=false := by rw [ext.old qi inRange,valQ,tree_correct,truthQ]
    have yes : m pi=true := by
      have hp := expression _ _ _ _ agree cp
      rw [assumed] at hp
      rw [valP,tree_correct]
      simpa [denote] using hp.symm
    obtain ⟨rows,member,passes⟩ := Prefix.from_roots _ plan xs m out (by
      intro j b mem; simp at mem
      rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption) (plan_agrees _ _ _ h.values _ matched) replayed
    obtain ⟨w,accepted⟩ := certified rows member
    exact False.elim (certifies_sound _ _ _ (Limbs.limbCertifies_sound _ _ _ accepted) passes)

end NativeProof.ScalarConstruction
