import audit.NativeProof.ScalarDag

namespace NativeProof.ScalarDag
open ScalarSource

inductive Unary where | negate | notBool | notProp | decide
inductive Expr where
  | var (id : Nat) | number (z : Int) | boolean (b : Bool) | proposition (b : Bool)
  | unary (op : Unary) (x : Expr) | binary (op : Op) (x y : Expr)
  | bind (id : Nat) (sort : Kind) (rhs body : Expr)

def skind : SVal → Kind | .num _ => .num | .bool _ => .bool | .prop _ => .prop
def sUnary : Unary → SVal → Option SVal
  | .negate,.num z => some (.num (-z)) | .notBool,.bool b => some (.bool (!b))
  | .notProp,.prop b => some (.prop (!b)) | .decide,.prop b => some (.bool b)
  | _,_ => none
def dUnary : Unary → DVal → Option DVal
  | .negate,.num r => some (.num (times (-1) r))
  | .notBool,.bool x => some (.bool (.neg x))
  | .notProp,.prop x => some (.prop (.neg x)) | .decide,.prop x => some (.bool x)
  | _,_ => none
def put (env : Nat → Option α) (i : Nat) (v : α) := fun j => if j=i then some v else env j

def evaluate (env : Nat → Option SVal) : Expr → Option SVal
  | .var i => env i | .number z => some (.num z) | .boolean b => some (.bool b)
  | .proposition b => some (.prop b)
  | .unary op x => (evaluate env x).bind (sUnary op)
  | .binary op x y => do math op (←evaluate env x) (←evaluate env y)
  | .bind i k rhs body => do
    let v ← evaluate env rhs
    guard (skind v == k)
    evaluate (put env i v) body

def compile (n : Nat) (env : Nat → Option DVal) : Expr → Option DVal
  | .var i => env i | .number z => some (.num (constant z)) | .boolean b => some (.bool (.constant b))
  | .proposition b => some (.prop (.constant b))
  | .unary op x => (compile n env x).bind (dUnary op)
  | .binary op x y => do lower actual n op (←compile n env x) (←compile n env y)
  | .bind i k rhs body => do
    let v ← compile n env rhs
    guard (kind v == k && (env i).isNone)
    compile n (put env i v) body

theorem unary_sound (op : Unary) (v y : DVal) (xs : List Int) (ok : dUnary op v=some y) :
    sUnary op (denote xs v) = some (denote xs y) := by
  cases op <;> cases v <;> simp [dUnary] at ok <;> subst y <;>
    simp [denote,sUnary,Formula.truth,val_times]

theorem expression (x : Expr) (env : Nat → Option DVal) (rho : Nat → Option SVal) (xs : List Int)
    (agree : ∀ i v, env i=some v → rho i=some (denote xs v))
    {v : DVal} (ok : compile xs.length env x=some v) : evaluate rho x=some (denote xs v) := by
  induction x generalizing env rho v with
  | var i => exact agree _ _ ok
  | number z => cases ok; simp [evaluate,denote,val_const]
  | boolean b => cases ok; rfl
  | proposition b => cases ok; rfl
  | unary op x ih =>
    obtain ⟨a,ha,hy⟩ := Option.bind_eq_some_iff.mp ok
    rw [evaluate,ih _ _ agree ha]
    exact unary_sound _ _ _ _ hy
  | binary op x y ihx ihy =>
    simp only [compile,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨a,ha,b,hb,hy⟩ := ok
    simp [evaluate,ihx _ _ agree ha,ihy _ _ agree hb,binary_sound _ _ _ _ _ hy]
  | bind i sort rhs body ihr ihb =>
    simp only [compile,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨a,ha,_,checked,hy⟩ := ok
    have k : kind a = sort := by simpa [guard] using (show kind a == sort from by
      simp [guard] at checked; exact beq_iff_eq.mpr checked.1)
    have sk : skind (denote xs a) = sort := by cases a <;> exact k
    simp [evaluate,ihr _ _ agree ha,sk,guard]
    apply ihb _ _ _ hy
    intro j d hv
    by_cases same : j=i
    · simp [put,same] at hv ⊢; rw [←hv]
    · simp [put,same] at hv ⊢; exact agree _ _ hv

def coordinate (i : Nat) : Row := fun j => if j=i+1 then 1 else 0

private theorem dot_at (xs : List Int) (off i : Nat) (hi : i<xs.length) :
    dot (fun j => if j=off+i then 1 else 0) off xs = xs[i] := by
  induction xs generalizing off i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      have tail : dot (fun j => if j=off+0 then 1 else 0) (off+1) xs = 0 := by
        apply dot_zero
        intro j lower _
        simp [show j ≠ off by omega]
      simp [dot,tail] at *
    | succ i =>
      have index : off+(i+1)=(off+1)+i := by omega
      have diff : off ≠ (off+1)+i := by omega
      simp [dot,index,diff,ih (off+1) i (by simpa using hi)]

theorem coordinate_value (xs : List Int) (i : Nat) (hi : i < xs.length) :
    value (coordinate i) xs = xs[i] := by
  have d := dot_at xs 1 i hi
  simpa [value,coordinate,Nat.add_comm] using d

def encodeBinder : SVal → Int
  | .num z => z | .bool b | .prop b => if b then 0 else -1
def binder (i : Nat) : SVal → DVal
  | .num _ => .num (coordinate i)
  | .bool _ => .bool (.atom (coordinate i))
  | .prop _ => .prop (.atom (coordinate i))

theorem binders (vs : List SVal) (i : Nat) (hi : i<vs.length) :
    denote (vs.map encodeBinder) (binder i vs[i]) = vs[i] := by
  have eqn := coordinate_value (vs.map encodeBinder) i (by simpa using hi)
  simp only [List.getElem_map] at eqn
  cases h : vs[i] with
  | num z => simp [binder,denote,eqn,h,encodeBinder]
  | bool b => cases b <;> simp [binder,denote,Formula.truth,eqn,h,encodeBinder]
  | prop b => cases b <;> simp [binder,denote,Formula.truth,eqn,h,encodeBinder]

/-- A scalar binder first acquires a dense column on use. Cache hits
keep their original column even when the remaining allocation budget is zero. -/
def allocate (used : List Nat) (id cap : Nat) : Option (List Nat × Nat) :=
  if id ∈ used then some (used,used.idxOf id)
  else if used.length<cap then some (used++[id],used.length) else none

private theorem at_index (used : List Nat) (id : Nat) (h : id ∈ used) :
    used[used.idxOf id]'(List.idxOf_lt_length_of_mem h) = id := by
  induction used with
  | nil => simp at h
  | cons head tail ih =>
    by_cases same : head=id
    · subst head; simp
    · have member : id ∈ tail := (List.mem_cons.mp h).resolve_left (Ne.symm same)
      simpa [List.idxOf_cons,cond_eq_ite,same] using ih member

theorem allocation (used out : List Nat) (id cap col : Nat) (unique : used.Nodup)
    (ok : allocate used id cap=some (out,col)) :
    out.Nodup ∧ out[col]?=some id ∧ col=out.idxOf id ∧
    (∀ j ∈ used, out.idxOf j=used.idxOf j) := by
  by_cases has : id ∈ used
  · simp [allocate,has] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨unique,List.getElem?_eq_some_iff.mpr ⟨_,at_index _ _ has⟩,rfl,by simp⟩
  · by_cases room : used.length<cap
    · simp [allocate,has,room] at ok
      obtain ⟨rfl,rfl⟩ := ok
      refine ⟨by simp [List.nodup_append,unique]; intro j hj e; exact has (e ▸ hj),by simp,by simp [List.idxOf_append,has],?_⟩
      intro j hj; simp [List.idxOf_append,hj]
    · simp [allocate,has,room] at ok

def layoutEnv (ids : List Nat) (rho : Nat → SVal) (id : Nat) : Option DVal :=
  if id ∈ ids then some (binder (ids.idxOf id) (rho id)) else none

/-- First-use order can be sparse or differ from declaration order.
The assigned integer coordinate realizes each binder's source value. -/
theorem sparse_environment (ids : List Nat) (rho : Nat → SVal) (id : Nat) (v : DVal)
    (found : layoutEnv ids rho id=some v) :
    some (rho id) = some (denote ((ids.map rho).map encodeBinder) v) := by
  by_cases has : id ∈ ids
  · simp [layoutEnv,has] at found
    subst v
    have h := binders (ids.map rho) (ids.idxOf id) (by simpa using List.idxOf_lt_length_of_mem has)
    simpa [at_index ids id has] using congrArg some h.symm
  · simp [layoutEnv,has] at found

theorem allocated_expression (x : Expr) (ids : List Nat) (rho : Nat → SVal) (v : DVal)
    (ok : compile ids.length (layoutEnv ids rho) x=some v) :
    evaluate (fun i => some (rho i)) x=some (denote ((ids.map rho).map encodeBinder) v) := by
  exact expression _ _ _ _ (sparse_environment ids rho) (by simpa using ok)

theorem aliased_column_loses_value :
    denote [2,7] (binder 0 (.num 7)) = .num 2 ∧ denote [2,7] (binder 1 (.num 7)) = .num 7 := by decide

/-- A certificate for every reference counterexample branch of the lowered
propositions proves the implication for the original typed expressions. -/
theorem weighted_implication (p q : Expr) (a b : Formula) (xs : List Int)
    (env : Nat → Option DVal) (rho : Nat → Option SVal)
    (agree : ∀ i v, env i=some v → rho i=some (denote xs v))
    (pa : compile xs.length env p=some (.prop a)) (qb : compile xs.length env q=some (.prop b))
    (cert : ∀ rows ∈ (Formula.both a (.neg b)).branches true,
        ∃ w, Limbs.limbCertifies rows w xs.length = true)
    (assumed : evaluate rho p=some (.prop true)) : evaluate rho q=some (.prop true) := by
  have h := expression _ _ _ _ agree pa
  rw [assumed] at h
  have yes : a.truth xs = true := by cases k : a.truth xs <;> simp_all [denote]
  have conclusion := Limbs.limb_implication_sound _ _ _ cert xs rfl yes
  simpa [denote,conclusion] using expression _ _ _ _ agree qb

private def truthAt (t : Table) (op : Op) (a b : DVal) := (lower t 0 op a b).map (denote [])
theorem four_false_controls :
    truthAt reverseOrder .le (.num (constant 1)) (.num (constant 2)) = some (.prop false) ∧
    truthAt changeStrict .gt (.num (constant 2)) (.num (constant 2)) = some (.prop true) ∧
    truthAt falseDisjunction .or (.prop (.constant true)) (.prop (.constant false)) = some (.prop false) ∧
    truthAt wrongFactor .mul (.num (constant 3)) (.num (constant 5)) = some (.num 25) := by decide

end NativeProof.ScalarDag
