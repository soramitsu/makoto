import audit.NativeProof.CountdownEmittedSource
import audit.NativeProof.CountdownProjection

/-! The structural part of `walk` in ob_schemas.mkt on the canonical declaration.
Each application/condition has the call or guard resulting from its own
symbol keys. The theorem about visits is independent of these annotations. -/
namespace NativeProof.CountdownEmitted
open Descent
abbrev Name := CountdownProjection.Name
abbrev Env := List Nat

inductive Leaf where | variable | integer | constant | ctor | nat | truth | falsity
  | boolTrue | boolFalse | unit | type | noneLit | seqLen | seqGet | seqSubrange
inductive Unary where | neg | not | bnot | proj
inductive Cond where | ite | dite | cite | cdite
inductive Quant where | existsE | forallE

def builtin (tag : Leaf) (arity : Nat) : Bool :=
  match tag,arity with
  | .seqLen,1 | .seqGet,2 | .seqSubrange,3 => true
  | _,_ => false

inductive Input where
  | leaf (tag : Leaf)
  | specFn (name : Name) | hole
  | unary (tag : Unary) (child : Input)
  | infixE (l r : Input) | update (base value : Input)
  | cond (tag : Cond) (guard : GuardKey) (c a b : Input)
  | letv (id : Nat) (rhs body : Input) | quant (tag : Quant) (id : Nat) (body : Input)
  | app (site : Call) (head : Input) (args : List Input)
  | matchE (scrutinee : Input) (arms : List Input) | listE (values : List Input)
  | structE (fields : List Input)

def sites : Walk → Nat
  | .empty => 0 | .site _ => 1
  | .pair a b => sites a + sites b
  | .ite c _ a b => sites c + sites a + sites b

structure Result where
  tree : Walk
  calls : Nat

def pack (w : Walk) : Result := ⟨w,sites w⟩

private def plain (a b : Option Walk) := do return Walk.pair (← a) (← b)
private def join (a b : Option Result) : Option Result := do
  let x ← a
  let y ← b
  return ⟨.pair x.tree y.tree,x.calls+y.calls⟩

private def branch (g : GuardKey) (c a b : Option Walk) := do return Walk.ite (← c) g (← a) (← b)
private def arms (g : GuardKey) (c a b : Option Result) : Option Result := do
  let x ← c
  let y ← a
  let z ← b
  return ⟨.ite x.tree g y.tree z.tree,x.calls+y.calls+z.calls⟩

private def blank := some (pack .empty)
private def sequence (run : Input → Option Walk) : List Input → Option Walk
  | [] => some .empty | x::xs => plain (run x) (sequence run xs)
private def sequenceR (run : Input → Option Result) : List Input → Option Result
  | [] => blank | x::xs => join (run x) (sequenceR run xs)

private theorem join_map (a b : Option Walk) : join (a.map pack) (b.map pack) = (plain a b).map pack := by
  cases a <;> cases b <;> rfl
private theorem branch_map (g : GuardKey) (c a b : Option Walk) :
    arms g (c.map pack) (a.map pack) (b.map pack) = (branch g c a b).map pack := by
  cases c <;> cases a <;> cases b <;> rfl
private theorem sequence_map (run : Input → Option Walk) (xs : List Input) :
    sequenceR (fun x => (run x).map pack) xs = (sequence run xs).map pack := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sequenceR,sequence,ih,join_map]

/-- Direct specification: every composite term contributes its children,
and a self application contributes one check after the argument checks. The
check of an unapplied self reference is deliberately distinct. -/
def requested (own : Name) : Nat → Env → Input → Option Walk
  | 0,_,_ => none
  | n+1,env,t =>
    let sub := requested own n env
    match t with
    | .leaf _ => some .empty
    | .specFn name => if name=own then none else some .empty
    | .hole => none
    | .unary _ x => sub x
    | .infixE x y | .update x y => plain (sub x) (sub y)
    | .cond _ g c a b => branch g (sub c) (sub a) (sub b)
    | .letv id rhs b => plain (sub rhs) (if id∈env then none else requested own n (id::env) b)
    | .quant _ id b => if id∈env then none else sub b
    | .app site head args =>
      let op := match head with
        | .specFn name => some (if name=own then .site site else .empty)
        | .leaf tag => if builtin tag args.length then some .empty else sub head
        | _ => sub head
      plain (sequence sub args) op
    | .matchE s xs => plain (sub s) (sequence sub xs)
    | .listE xs | .structE xs => sequence sub xs

/-- A successful structural walk retains the checked work and the actual
increment of the call counter in `walk`. Resource failures can only cut it short. -/
def run (own : Name) : Nat → Env → Input → Option Result
  | 0,_,_ => none
  | n+1,env,t =>
    let sub := run own n env
    match t with
    | .leaf _ => blank
    | .specFn name => if name=own then none else blank
    | .hole => none
    | .unary _ x => sub x
    | .infixE a b => join (sub a) (sub b)
    | .update a b => join (sub a) (if Source.updateValue then sub b else blank)
    | .cond _ g c a b => arms g (if Source.guardWork then sub c else blank) (sub a) (sub b)
    | .letv id rhs b =>
      join (if Source.strictRhs then sub rhs else blank)
        (if id∈env then none else run own n (id::env) b)
    | .quant _ id b => if id∈env then none else sub b
    | .app site head args =>
      let evaluated := sequenceR sub args
      match head with
      | .specFn name => join evaluated (if name=own then some ⟨.site site,Source.tick⟩ else blank)
      | .leaf tag => join evaluated (if builtin tag args.length then blank else if Source.fallbackHead then sub head else blank)
      | _ => join evaluated (if Source.fallbackHead then sub head else blank)
    | .matchE s xs => join (sub s) (if Source.matchArms then sequenceR sub xs else blank)
    | .listE xs => sequenceR sub xs
    | .structE xs => if Source.fields then sequenceR sub xs else blank

theorem traversal (own : Name) (depth : Nat) (env : Env) (t : Input) :
    run own depth env t = (requested own depth env t).map pack := by
  induction depth generalizing env t with
  | zero => rfl
  | succ n ih =>
    have blocks (xs : List Input) :
        sequenceR (run own n env) xs = (sequence (requested own n env) xs).map pack := by
      rw [show run own n env = (fun x => (requested own n env x).map pack) from funext (ih env)]
      exact sequence_map _ _
    cases t with
    | leaf | hole => rfl
    | specFn name => by_cases same : name=own <;> simp [run,requested,same,blank]
    | unary => exact ih _ _
    | infixE | update => simp [run,requested,ih,join_map,Source.updateValue]
    | cond => simp [run,requested,ih,branch_map,Source.guardWork]
    | quant tag id b => by_cases h : id∈env <;> simp [run,requested,h,ih]
    | letv id rhs b =>
      by_cases h : id∈env
      · simp only [run,requested,Source.strictRhs,if_true,h,ih]
        cases requested own n env rhs <;> rfl
      · simp [run,requested,h,ih,join_map,Source.strictRhs]
    | listE xs | structE xs => simp [run,requested,blocks,Source.fields]
    | matchE s xs => simp [run,requested,ih,blocks,join_map,Source.matchArms]
    | app site head args =>
      cases head <;> simp only [run,requested,ih,blocks,Source.fallbackHead,if_true]
      all_goals first | apply join_map | skip
      case leaf tag =>
        by_cases h : builtin tag args.length <;> simp only [h,if_true,if_false,Bool.false_eq_true]
        · cases sequence (requested own n env) args <;> rfl
        · apply join_map
      case specFn name =>
        by_cases h : name=own <;> simp only [h,if_true,if_false] <;>
          cases sequence (requested own n env) args <;> rfl

theorem exact_calls (ok : run own budget env term = some r) :
    requested own budget env term = some r.tree ∧ r.calls = sites r.tree := by
  rw [traversal] at ok
  obtain ⟨tree,success,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨success,rfl⟩

theorem emitted_rank (model : Interprets table value seq)
    (ok : run own budget env term = some r) (checks : Walk.check table r.tree = true)
    (original : requested own budget env term = some actual)
    (onPath : Reach value call actual) :
    ((measures value seq call).2+1).toNat < ((measures value seq call).1+1).toNat := by
  have h := (exact_calls ok).1
  rw [original] at h
  exact walk_decreases model checks (Option.some.inj h ▸ onPath)

def finalCounts (raw emitted : Nat) := raw != 0 && raw == emitted

/-- The two walks inspect potentially different trees. Each complete tree
has its own occurrence proof. The final count check supplies agreement of
cardinality and the nonempty condition, without assuming site identities. -/
theorem complete_declaration
    (rawOk : CountdownProjection.declaration names params fuel own requirements body = some (guards,lowered))
    (emitOk : run own budget locals emitted = some result)
    (counts : finalCounts (CountdownProjection.count own (CountdownProjection.view lowered)) result.calls = true) :
    requirements.mapM (CountdownProjection.observed names params fuel []) = some (CountdownProjection.views guards) ∧
    CountdownProjection.counts own (CountdownProjection.views guards) = 0 ∧
    CountdownProjection.observed names params fuel [] body = some (CountdownProjection.view lowered) ∧
    requested own budget locals emitted = some result.tree ∧
    0 < sites result.tree ∧ sites result.tree = CountdownProjection.count own (CountdownProjection.view lowered) := by
  have ⟨reqs,noneSeen,raw⟩ := CountdownProjection.whole_input rawOk
  have ⟨walk,tick⟩ := exact_calls emitOk
  rcases Bool.and_eq_true_iff.mp counts with ⟨nonzero,equalCounts⟩
  have eq := beq_iff_eq.mp equalCounts
  have nz : CountdownProjection.count own (CountdownProjection.view lowered) ≠ 0 := by simpa using nonzero
  exact ⟨reqs,noneSeen,raw,walk,by omega,by omega⟩

end NativeProof.CountdownEmitted
