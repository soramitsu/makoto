import audit.NativeProof.StructuralIntern

namespace NativeProof.DirectFormula
open ScalarNodes ScalarConstruction StructuralIntern

inductive SortTag where | prop | bool deriving DecidableEq
inductive Operator where | conj | disj | iff | imp | eq | ne

def Operator.input : Operator → SortTag
  | .eq | .ne => .bool
  | _ => .prop

/-- The typed logical constructors accepted by the Rust term visitor. -/
inductive Term : SortTag → Type where
  | var (tag : SortTag) (id : Nat) : Term tag
  | lit (tag : SortTag) (v : Bool) : Term tag
  | neg (p : Term tag) : Term tag
  | toBool (p : Term .prop) : Term .bool
  | binary (op : Operator) (p q : Term op.input) : Term .prop

def interpretation (op : Operator) (p q : Bool) := match op with
  | .conj => p && q
  | .disj => p || q
  | .iff | .eq => p == q
  | .ne => !(p == q)
  | .imp => !p || q

def source (env : SortTag → Nat → Bool) : Term tag → Bool
  | .var t id => env t id
  | .lit _ b => b
  | .neg p => !(source env p)
  | .toBool p => source env p
  | .binary k p q => interpretation k (source env p) (source env q)

-- These instructions use the two existing operand IDs after both recursive
-- visits. In particular the implication's negation follows the right visit.
def binary [DecidableEq A] (op : Operator) (s : Arena A) (i j : Nat) : Arena A × Nat :=
  match op with
  | .conj => StructuralIntern.insert s (.binary .conj i j)
  | .disj => StructuralIntern.insert s (.binary .disj i j)
  | .iff | .eq => StructuralIntern.insert s (.binary .equiv i j)
  | .imp =>
    let (mid, k) := StructuralIntern.insert s (.neg i)
    StructuralIntern.insert mid (.binary .disj k j)
  | .ne =>
    let (mid, k) := StructuralIntern.insert s (.binary .equiv i j)
    StructuralIntern.insert mid (.neg k)

abbrev Run (A : Type) := Arena A → Option (Arena A × Nat)

def Operator.rust : Operator → ScalarSource.Op
  | .conj => .and | .disj => .or | .iff => .iff | .imp => .imp | .eq => .eq | .ne => .ne

def SortTag.kind : SortTag → ScalarSource.Kind | .prop => .prop | .bool => .bool

-- ScalarSource.actual is emitted by running the production Rust dispatcher
-- against symbolic operands. Execute its intermediate requests in order.
def instructions [DecidableEq A] (i j : Nat) : ScalarSource.Gate → Run A
  | .left, s => some (s,i)
  | .right, s => some (s,j)
  | .nonnegative _, _ => none
  | .neg p, s => do
    let (mid,k) ← instructions i j p s
    return StructuralIntern.insert mid (.neg k)
  | .both p q, s => do
    let (a,l) ← instructions i j p s
    let (b,r) ← instructions i j q a
    return StructuralIntern.insert b (.binary .conj l r)
  | .either p q, s => do
    let (a,l) ← instructions i j p s
    let (b,r) ← instructions i j q a
    return StructuralIntern.insert b (.binary .disj l r)
  | .iff p q, s => do
    let (a,l) ← instructions i j p s
    let (b,r) ← instructions i j q a
    return StructuralIntern.insert b (.binary .equiv l r)

def dispatch [DecidableEq A] (op : Operator) (s : Arena A) (i j : Nat) : Option (Arena A × Nat) :=
  match ScalarSource.actual op.rust op.input.kind op.input.kind false false with
  | .prop program => instructions i j program s
  | _ => none

theorem dispatch_exact [DecidableEq A] (op : Operator) (s : Arena A) (i j : Nat) :
    dispatch op s i j = some (binary op s i j) := by cases op <;> rfl

def lower [DecidableEq A] (read : SortTag → Nat → Run A) : Term tag → Run A
  | .var t id, s => read t id s
  | .lit _ b, s => some (StructuralIntern.insert s (.literal b))
  | .neg p, s => do
    let (mid, i) ← lower read p s
    return StructuralIntern.insert mid (.neg i)
  | .toBool p, s => lower read p s
  | .binary op p q, s => do
    let (left, i) ← lower read p s
    let (right, j) ← lower read q left
    dispatch op right i j

/-- A successful visit returns a usable ID and preserves the source meaning
of every previously constructed node. -/
structure Result [DecidableEq A] (atom : A → Bool) (m : Nat → Bool) (s out : Arena A)
    (id : Nat) (v : Bool) : Prop where
  wellFormed : WellFormed out
  semantics : ∃ next, Good atom next out.nodes ∧ Extends m next s.nodes.length out.nodes.length ∧
    id < out.nodes.length ∧ next id = v

private theorem single [DecidableEq A] (atom : A → Bool) (m : Nat → Bool) (s : Arena A)
    (wf : WellFormed s) (good : Good atom m s.nodes) (node : Node A) (ready : InRange s.nodes node) :
    Result atom m s (StructuralIntern.insert s node).1 (StructuralIntern.insert s node).2 (meaning atom m node) :=
  ⟨(insert_add s wf node ready).2.1, insert_meaning s wf node ready atom m good⟩

private theorem join (first : Extends a b n k) (second : Extends b c k l) : Extends a c n l :=
  ⟨Nat.le_trans first.size second.size, fun j hj => (second.old j (Nat.lt_of_lt_of_le hj first.size)).trans (first.old j hj)⟩

theorem binary_correct [DecidableEq A] (atom : A → Bool) (m : Nat → Bool) (s : Arena A)
    (wf : WellFormed s) (good : Good atom m s.nodes) (op : Operator) (i j : Nat)
    (hi : i < s.nodes.length) (hj : j < s.nodes.length) :
    Result atom m s (binary op s i j).1 (binary op s i j).2 (interpretation op (m i) (m j)) := by
  have one := fun (k : ScalarSource.Bin) =>
    single atom m s wf good (.binary k i j) (by simpa [InRange,refs] using And.intro hi hj)
  cases op with
  | conj => exact one .conj
  | disj => exact one .disj
  | iff | eq => exact one .equiv
  | imp =>
    let res := StructuralIntern.insert s (.neg i)
    obtain ⟨wf₁, m₁, good₁, ext₁, hk, vk⟩ := single atom m s wf good (.neg i) (by simpa [InRange,refs] using hi)
    have hj₁ : j < res.1.nodes.length := Nat.lt_of_lt_of_le hj ext₁.size
    obtain ⟨wf₂, m₂, good₂, ext₂, hr, vr⟩ := single atom m₁ res.1 wf₁ good₁ (.binary .disj res.2 j)
      (by simpa [InRange,refs] using And.intro hk hj₁)
    refine ⟨wf₂,m₂,good₂,join ext₁ ext₂,hr,?_⟩
    change m₂ (StructuralIntern.insert res.1 (.binary .disj res.2 j)).2 = (!m i || m j)
    change _ = (m₁ res.2 || m₁ j) at vr
    change m₁ res.2 = !m i at vk
    rw [vr,vk,ext₁.old _ hj]
  | ne =>
    let res := StructuralIntern.insert s (.binary .equiv i j)
    obtain ⟨wf₁,m₁,good₁,ext₁,hk,vk⟩ := one .equiv
    obtain ⟨wf₂,m₂,good₂,ext₂,hr,vr⟩ := single atom m₁ res.1 wf₁ good₁ (.neg res.2)
      (by simpa [InRange,refs] using hk)
    refine ⟨wf₂,m₂,good₂,join ext₁ ext₂,hr,?_⟩
    change m₂ (StructuralIntern.insert res.1 (.neg res.2)).2 = !(m i == m j)
    change _ = !m₁ res.2 at vr
    change m₁ res.2 = (m i == m j) at vk
    rw [vr,vk]

/-- The induction generates the interning requests and their input bounds
from the original term. A variable delegate may extend the graph and need
only justify its own returned ID. Reused variable IDs need no insertion. -/
theorem lowered [DecidableEq A] (atom : A → Bool) (env : SortTag → Nat → Bool)
    (read : SortTag → Nat → Run A)
    (base : Nat → Bool) (size : Nat)
    (variableOk : ∀ t k s out id m, WellFormed s → Good atom m s.nodes → Extends base m size s.nodes.length →
      read t k s = some (out,id) → Result atom m s out id (env t k))
    (e : Term tag) (s out : Arena A) (id : Nat) (m : Nat → Bool)
    (wf : WellFormed s) (good : Good atom m s.nodes) (prefixOk : Extends base m size s.nodes.length)
    (ok : lower read e s = some (out,id)) :
    Result atom m s out id (source env e) := by
  induction e generalizing s out id m with
  | var t k => exact variableOk t k s out id m wf good prefixOk ok
  | lit t b =>
    have same : StructuralIntern.insert s (.literal b) = (out,id) := Option.some.inj ok
    have h := single atom m s wf good (.literal b) (by simp [InRange,refs])
    simpa only [same] using h
  | toBool p ih => exact ih _ _ _ _ wf good prefixOk ok
  | neg p ih =>
    cases found : lower read p s with
    | none => simp [lower,found] at ok
    | some pair =>
      obtain ⟨mid,k⟩ := pair
      obtain ⟨wf₁,m₁,g₁,ext₁,hk,vk⟩ := ih _ _ _ _ wf good prefixOk found
      have same : StructuralIntern.insert mid (.neg k) = (out,id) := by simpa [lower,found] using ok
      obtain ⟨wf₂,m₂,g₂,ext₂,hr,vr⟩ := single atom m₁ mid wf₁ g₁ (.neg k) (by simpa [InRange,refs] using hk)
      simp only [same] at wf₂ g₂ ext₂ hr vr
      exact ⟨wf₂,m₂,g₂,join ext₁ ext₂,hr,vr.trans (congrArg (!·) vk)⟩
  | binary op p q ihp ihq =>
    cases left : lower read p s with
    | none => simp [lower,left] at ok
    | some pair =>
      obtain ⟨a,i⟩ := pair
      cases right : lower read q a with
      | none => simp [lower,left,right] at ok
      | some pair =>
        obtain ⟨b,j⟩ := pair
        obtain ⟨wf₁,m₁,g₁,ext₁,hi,vi⟩ := ihp _ _ _ _ wf good prefixOk left
        obtain ⟨wf₂,m₂,g₂,ext₂,hj,vj⟩ := ihq _ _ _ _ wf₁ g₁ (join prefixOk ext₁) right
        have same : binary op b i j = (out,id) := by simpa [lower,left,right,dispatch_exact] using ok
        obtain ⟨wf₃,m₃,g₃,ext₃,hr,vr⟩ := binary_correct atom m₂ b wf₂ g₂ op i j (Nat.lt_of_lt_of_le hi ext₂.size) hj
        simp only [same] at wf₃ g₃ ext₃ hr vr
        exact ⟨wf₃,m₃,g₃,join (join ext₁ ext₂) ext₃,hr,by rwa [ext₂.old _ hi,vi,vj] at vr⟩

def SortTag.value : SortTag → Bool → ScalarDag.SVal
  | .prop,b => .prop b
  | .bool,b => .bool b

def expression : Term tag → ScalarDag.Expr
  | .var _ id => .var id
  | .lit .prop b => .proposition b
  | .lit .bool b => .boolean b
  | .neg (tag := t) p =>
    .unary (match t with | .prop => .notProp | .bool => .notBool) (expression p)
  | .toBool p => .unary .decide (expression p)
  | .binary op p q => .binary op.rust (expression p) (expression q)

def declared (rho : Nat → Option ScalarDag.SVal) (env : SortTag → Nat → Bool) : Term tag → Prop
  | .var t id => rho id = some (t.value (env t id))
  | .lit _ _ => True
  | .neg p | .toBool p => declared rho env p
  | .binary _ p q => declared rho env p ∧ declared rho env q

theorem source_expression (rho : Nat → Option ScalarDag.SVal) (env : SortTag → Nat → Bool)
    (e : Term tag) (typed : declared rho env e) :
    ScalarDag.evaluate rho (expression e) = some (tag.value (source env e)) := by
  induction e with
  | var t id => exact typed
  | lit t b => cases t <;> rfl
  | @neg t p ih =>
    cases t <;> simp only [expression, ScalarDag.evaluate, ih typed] <;> rfl
  | toBool p ih => simp only [expression, ScalarDag.evaluate, ih typed]; rfl
  | binary op p q ihp ihq =>
    simp only [expression,ScalarDag.evaluate,ihp typed.1,ihq typed.2]
    cases op <;> rfl

theorem semantic_root [DecidableEq A] (atom : A → Bool) (rho : Nat → Option ScalarDag.SVal)
    (env : SortTag → Nat → Bool) (read : SortTag → Nat → Run A)
    (base : Nat → Bool) (size : Nat)
    (variableOk : ∀ t k s out id m, WellFormed s → Good atom m s.nodes → Extends base m size s.nodes.length →
      read t k s = some (out,id) → Result atom m s out id (env t k))
    (e : Term tag) (typed : declared rho env e) (s out : Arena A) (id : Nat) (m : Nat → Bool)
    (wf : WellFormed s) (good : Good atom m s.nodes) (prefixOk : Extends base m size s.nodes.length)
    (done : lower read e s = some (out,id)) :
    ∃ next, WellFormed out ∧ Good atom next out.nodes ∧ Extends m next s.nodes.length out.nodes.length ∧
      id < out.nodes.length ∧ ScalarDag.evaluate rho (expression e) = some (tag.value (next id)) := by
  obtain ⟨formed,next,valid,preserved,bound,root⟩ := lowered atom env read base size variableOk e s out id m wf good prefixOk done
  exact ⟨next,formed,valid,preserved,bound,by rw [root,source_expression rho env e typed]⟩

def cached (ports : SortTag → Nat → Option Nat) (tag : SortTag) (binder : Nat) : Run A := fun s => do
  let i ← ports tag binder
  return (s,i)

/-- Old ports keep their original meaning across both child visits. -/
theorem cached_result [DecidableEq A] (atom : A → Bool) (env : SortTag → Nat → Bool)
    (ports : SortTag → Nat → Option Nat) (e : Term tag)
    (s out : Arena A) (id : Nat) (m : Nat → Bool) (wf : WellFormed s) (good : Good atom m s.nodes)
    (bound : ∀ t k i, ports t k = some i → i < s.nodes.length ∧ m i = env t k)
    (done : lower (cached ports) e s = some (out,id)) : Result atom m s out id (source env e) := by
  apply lowered atom env (cached ports) m s.nodes.length _ e s out id m wf good
    ⟨Nat.le_refl _, fun _ _ => rfl⟩ done
  intro t k state result idx now formed valid ext ok
  cases port : ports t k with
  | none => simp [cached,port] at ok
  | some i =>
    have same : state = result ∧ i = idx := by simpa [cached,port] using ok
    rcases same with ⟨rfl,rfl⟩
    obtain ⟨hi,val⟩ := bound t k i port
    exact ⟨formed,now,valid,⟨Nat.le_refl _,fun _ _ => rfl⟩,Nat.lt_of_lt_of_le hi ext.size,
      (ext.old _ hi).trans val⟩

/-- A cached logical binding returns its original ID. For an arbitrarily
nested term containing only such reads, no delegate correctness hypothesis
or external sequence of node requests remains. -/
theorem cached_root [DecidableEq A] (atom : A → Bool) (rho : Nat → Option ScalarDag.SVal)
    (env : SortTag → Nat → Bool) (ports : SortTag → Nat → Option Nat) (e : Term tag)
    (s out : Arena A) (id : Nat) (m : Nat → Bool) (typed : declared rho env e)
    (wf : WellFormed s) (good : Good atom m s.nodes)
    (bound : ∀ t k i, ports t k = some i → i < s.nodes.length ∧ m i = env t k)
    (done : lower (cached ports) e s = some (out,id)) :
    ∃ next, WellFormed out ∧ Good atom next out.nodes ∧ Extends m next s.nodes.length out.nodes.length ∧
      id < out.nodes.length ∧ ScalarDag.evaluate rho (expression e) = some (tag.value (next id)) := by
  obtain ⟨formed,next,valid,ext,hi,val⟩ := cached_result atom env ports e s out id m wf good bound done
  exact ⟨next,formed,valid,ext,hi,by rw [val,source_expression rho env e typed]⟩

end NativeProof.DirectFormula
