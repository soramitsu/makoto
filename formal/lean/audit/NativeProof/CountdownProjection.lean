import audit.NativeProof.CountdownProjectionSource
import audit.NativeProof.DescentWalk

/-! Compare the production projection with observations of the original
Core. A path keeps conditional structure, strict lets, scoped variable keys,
and every called declaration's resolved name and argument boundaries. -/
namespace NativeProof.CountdownProjection
set_option linter.unusedSimpArgs false

structure Name where
  moduleName : String
  item : String
  deriving DecidableEq

inductive Trace where
  | atom | var (key : Nat)
  | children (xs : List Trace)
  | call (name : Name) (args : List Trace)
  | conditional (test yes no : Trace)
  | local (fresh : Nat) (rhs body : Trace)

inductive Logic where
  | atom | var (key : Nat)
  | unary (x : Logic) | binary (a b : Logic)
  | builtin (args : List Logic)
  | spec (name : Name) (args : List Logic)
  | ite (g yes no : Logic) | letv (fresh : Nat) (rhs body : Logic)

mutual
  def view : Logic → Trace
    | .atom => .atom | .var k => .var k
    | .unary x => .children [view x]
    | .binary a b => .children [view a,view b]
    | .builtin xs => .children (views xs)
    | .spec n xs => .call n (views xs)
    | .ite g a b => .conditional (view g) (view a) (view b)
    | .letv k rhs b => .local k (view rhs) (view b)
  def views : List Logic → List Trace
    | [] => [] | x::xs => view x :: views xs
end

inductive Core where
  | literal | parameter (id : Nat) | bound (id : Nat)
  | pass (x : Core) | unary (x : Core) | binary (a b : Core)
  -- Operations without a meaning for the measure, by their number of parts.
  | opaqueOne (x : Core) | opaqueTwo (a b : Core) | opaqueThree (a b c : Core)
  | children (args : List Core) | call (id : Nat) (args : List Core)
  | conditional (test yes no : Core)
  | letv (id fresh : Nat) (ranged : Bool) (rhs body : Core)
  | quantified (binders : List (Nat × Nat × Option (Core × Core))) (body : Core)
  | mapEmpty | setEmpty
  | mapDom (m : Core) | setLen (s : Core)
  | mapRemove (m k : Core) | mapGet (m k : Core)
  | setInsert (s k : Core) | setRemove (s k : Core) | setContains (s k : Core)
  | mapInsert (m k v : Core)
  | unsupportedMatch

abbrev Env := List (Nat × Nat)
abbrev Names := Nat → Option Name
abbrev Ranges := List (Nat × Nat × Option (Core × Core))

def keep (b : Bool) (xs : List α) := if b then xs else []

/-- Each binder's bounds are read in the old scope. Later ranges and the
body see the new binder. The caller's scope is persistent. -/
def ranges (eval : Env → Core → Option α) (env : Env) : Ranges → Option (List α × Env)
  | [] => some ([],env)
  | (id,fresh,r)::bs => do
    let pair ← match r with
      | none => some []
      | some (lo,hi) => do pure ([← eval env lo] ++ keep Source.upper [← eval env hi])
    guard ((env.lookup id).isNone)
    let (more,inner) ← ranges eval ((id,fresh)::env) bs
    return (pair++more,inner)

def project (names : Names) (params : Env) : Nat → Env → Core → Option Logic
  | 0,_,_ => none
  | n+1,env,t => do
    let sub := project names params n env
    match t with
    | .literal => return .atom
    | .parameter id => return .var (← params.lookup id)
    | .bound id => return .var (← env.lookup id)
    | .pass x => sub x
    | .unary x => return .unary (← sub x)
    | .binary a b => return .binary (← sub a) (← sub b)
    | .children xs => return .builtin (← xs.mapM sub)
    -- No arithmetic interpretation, even for the cardinality of a set.
    -- A single uninterpreted node retains all child traces.
    | .mapEmpty | .setEmpty => return .builtin []
    -- `read_spec` builds the node in one place for each number of parts, so
    -- the other operations share the statements of the collections.
    | .opaqueOne x | .mapDom x | .setLen x => return .builtin (keep Source.collectionUnary [← sub x])
    | .opaqueTwo m k | .mapRemove m k | .mapGet m k | .setInsert m k | .setRemove m k | .setContains m k =>
      return .builtin (keep Source.collectionBase [← sub m] ++ keep Source.collectionKey [← sub k])
    | .opaqueThree m k v | .mapInsert m k v =>
      return .builtin (keep Source.insertBase [← sub m] ++ keep Source.insertKey [← sub k] ++
        keep Source.insertValue [← sub v])
    | .call id xs =>
      let name ← names id
      return .spec name (keep Source.arguments (← xs.mapM sub))
    | .conditional g a b => return .ite (← sub g) (← sub a) (← sub b)
    | .letv id fresh ranged rhs body =>
      guard (!ranged)
      let v ← sub rhs
      guard ((env.lookup id).isNone)
      let b ← project names params n ((id,fresh)::env) body
      return .letv fresh (if Source.rhs then v else .atom) b
    | .quantified bs body =>
      let (xs,inner) ← ranges (project names params n) env bs
      let v ← project names params n inner body
      return .builtin (xs ++ keep Source.quantBody [v])
    | .unsupportedMatch => none

/-- Direct observation of the Core input. Successful projection already
established scope and shape so the reference may ignore rejection checks. -/
def observedRanges (eval : Env → Core → Option Trace) (env : Env) : Ranges → Option (List Trace × Env)
  | [] => some ([],env)
  | (id,k,none)::rest => observedRanges eval ((id,k)::env) rest
  | (id,k,some (a,b))::rest => do
    let x ← eval env a
    let y ← eval env b
    let (children,scope) ← observedRanges eval ((id,k)::env) rest
    return (x::y::children,scope)

def observed (names : Names) (params : Env) : Nat → Env → Core → Option Trace
  | 0,_,_ => none
  | n+1,env,t => do
    let sub := observed names params n env
    match t with
    | .literal => return .atom
    | .parameter id => return .var (← params.lookup id)
    | .bound id => return .var (← env.lookup id)
    | .pass x => sub x
    | .unary x | .opaqueOne x => return .children [← sub x]
    | .binary a b => return .children [← sub a,← sub b]
    | .children xs => return .children (← xs.mapM sub)
    | .mapEmpty | .setEmpty => return .children []
    | .mapDom x | .setLen x => return .children [← sub x]
    | .opaqueTwo m k | .mapRemove m k | .mapGet m k | .setInsert m k | .setRemove m k | .setContains m k =>
      return .children [← sub m, ← sub k]
    | .opaqueThree m k v | .mapInsert m k v => return .children [← sub m, ← sub k, ← sub v]
    | .call id xs => return .call (← names id) (← xs.mapM sub)
    | .conditional g a b => return .conditional (← sub g) (← sub a) (← sub b)
    | .letv id fresh _ rhs b =>
      return .local fresh (← sub rhs) (← observed names params n ((id,fresh)::env) b)
    | .quantified bs b =>
      let (children,scope) ← observedRanges (observed names params n) env bs
      return .children (children ++ [← observed names params n scope b])
    | .unsupportedMatch => none

private theorem mapped {p : Core → Option Logic} {q : Core → Option Trace}
    (ih : ∀ x v, p x = some v → q x = some (view v)) (xs : List Core)
    {out : List Logic} (ok : xs.mapM p = some out) : xs.mapM q = some (views out) := by
  induction xs generalizing out with
  | nil => simp at ok; subst out; rfl
  | cons x xs rec =>
    cases h : p x with
    | none => simp [List.mapM_cons,h] at ok
    | some v =>
      cases tail : xs.mapM p with
      | none => simp [List.mapM_cons,h,tail] at ok
      | some vs =>
        simp [List.mapM_cons,h,tail] at ok
        subst out
        simp [List.mapM_cons,ih _ _ h,rec tail,views]

private theorem views_append (xs ys : List Logic) : views (xs++ys) = views xs ++ views ys := by
  induction xs with | nil => rfl | cons x xs ih => simp [views,ih]

private theorem range_exact {p : Env → Core → Option Logic} {q : Env → Core → Option Trace}
    (ih : ∀ env x v, p env x = some v → q env x = some (view v))
    (bs : Ranges) (env : Env) {xs inner}
    (ok : ranges p env bs = some (xs,inner)) :
    observedRanges q env bs = some (views xs,inner) := by
  induction bs generalizing env xs inner with
  | nil => simp [ranges] at ok; obtain ⟨rfl,rfl⟩ := ok; rfl
  | cons binder bs rec =>
    obtain ⟨id,key,r⟩ := binder
    cases fresh : (env.lookup id).isNone <;> cases r with
    | none =>
      cases tail : ranges p ((id,key)::env) bs with
      | none => simp [ranges,guard,fresh,tail] at ok
      | some pair =>
        obtain ⟨more,scope⟩ := pair
        simp [ranges,guard,fresh,tail] at ok
        all_goals obtain ⟨rfl,rfl⟩ := ok <;> exact rec _ tail
    | some pair =>
      obtain ⟨a,b⟩ := pair
      cases ha : p env a <;> cases hb : p env b <;> cases tail : ranges p ((id,key)::env) bs with
      | none => simp [ranges,guard,ha,hb,tail,fresh,keep,Source.upper] at ok
      | some pair =>
        obtain ⟨more,scope⟩ := pair
        simp [ranges,guard,ha,hb,tail,fresh,keep,Source.upper] at ok
        all_goals obtain ⟨rfl,rfl⟩ := ok
        all_goals simp_all [observedRanges,views,rec _ tail]

theorem projection_exact (names : Names) (params : Env) (fuel : Nat) (env : Env) (t : Core)
    {out : Logic} (ok : project names params fuel env t = some out) :
    observed names params fuel env t = some (view out) := by
  induction fuel generalizing env t out with
  | zero => simp [project] at ok
  | succ n ih =>
    cases t with
    | literal | parameter | bound =>
      simpa [project,observed,view,Bind.bind,Option.bind_eq_some_iff] using
        congrArg (Option.map view) ok
    | pass x => exact ih _ _ ok
    | unsupportedMatch => simp [project] at ok
    | unary x =>
      cases h : project names params n env x <;> simp_all [project,observed,view,views] <;> subst out <;> rfl
    | binary a b =>
      cases ha : project names params n env a <;> cases hb : project names params n env b <;>
        simp_all [project,observed,view] <;> subst out <;> rfl
    | mapEmpty | setEmpty => simp [project] at ok; subst out; rfl
    | opaqueOne x | mapDom x | setLen x =>
      cases h : project names params n env x <;>
        simp_all [project,observed,view,views,keep,Source.collectionUnary] <;> subst out <;> rfl
    | opaqueTwo m k | mapRemove m k | mapGet m k | setInsert m k | setRemove m k | setContains m k =>
      cases hm : project names params n env m <;> cases hk : project names params n env k <;>
        simp_all [project,observed,view,views,keep,Source.collectionBase,Source.collectionKey] <;>
        subst out <;> rfl
    | opaqueThree m k v | mapInsert m k v =>
      cases hm : project names params n env m <;> cases hk : project names params n env k <;>
        cases hv : project names params n env v <;>
        simp_all [project,observed,view,views,keep,Source.insertBase,Source.insertKey,Source.insertValue] <;>
        subst out <;> rfl
    | children xs | call id xs =>
      first | cases name : names id <;> simp [project,name] at ok | skip
      all_goals cases h : xs.mapM (project names params n env) with
      | none => simp_all [project]
      | some vs =>
        have eq := mapped (fun x _ hx => ih env x hx) xs h
        simp_all [project,observed,Source.arguments,keep,view]
        all_goals subst out; rfl
    | conditional g a b =>
      cases hg : project names params n env g <;> cases ha : project names params n env a <;>
        cases hb : project names params n env b <;> simp_all [project,observed,view] <;> subst out <;> rfl
    | letv id fresh ranged rhs b =>
      cases ranged <;> cases hv : project names params n env rhs <;>
        cases free : (env.lookup id).isNone <;> cases h : project names params n ((id,fresh)::env) b <;>
        simp_all [project,guard,failure,observed,Source.rhs,view] <;> subst out <;> rfl
    | quantified bs b =>
      cases hr : ranges (project names params n) env bs with
      | none => simp [project,hr] at ok
      | some pair =>
        obtain ⟨xs,scope⟩ := pair
        have hq := range_exact (fun e x _ hx => ih e x hx) bs env hr
        cases hb : project names params n scope b <;> simp_all [project,observed,view,views_append,views,Source.quantBody,keep] <;> subst out <;> simp [view,views_append,views]

mutual
  def count (own : Name) : Trace → Nat
    | .atom | .var _ => 0
    | .children xs => counts own xs
    | .call n xs => counts own xs + (if n=own then 1 else 0)
    | .conditional g a b => count own g + count own a + count own b
    | .local _ v b => count own v + count own b
  def counts (own : Name) : List Trace → Nat
    | [] => 0 | x::xs => count own x + counts own xs
end

def declaration (names : Names) (params : Env) (fuel : Nat) (own : Name)
    (requirements : List Core) (body : Core) : Option (List Logic × Logic) := do
  let guards ← requirements.mapM (project names params fuel [])
  guard (counts own (views guards) = 0)
  let rhs ← project names params fuel [] body
  return (guards,rhs)

theorem whole_input
    (ok : declaration names params fuel own requirements body = some (guards,output)) :
    requirements.mapM (observed names params fuel []) = some (views guards) ∧
    counts own (views guards) = 0 ∧ observed names params fuel [] body = some (view output) := by
  cases hr : requirements.mapM (project names params fuel []) with
  | none => simp [declaration,hr] at ok
  | some rs =>
    by_cases noCalls : counts own (views rs) = 0
    · cases hb : project names params fuel [] body with
      | none => simp [declaration,hr,hb,guard,noCalls] at ok
      | some out =>
        simp [declaration,hr,hb,guard,noCalls] at ok
        obtain ⟨rfl,rfl⟩ := ok
        exact ⟨mapped (fun x _ hx => projection_exact names params fuel [] x hx) requirements hr,
          noCalls,projection_exact names params fuel [] body hb⟩
    · simp [declaration,hr,guard,noCalls,failure] at ok

open Descent

/- Keep a distinct reversed child-index address for every observed site.
Conditions with the same call structure can denote different comparisons. -/
mutual
  def schedule (own : Name) (site : List Nat → List Trace → Call)
      (test : List Nat → Trace → GuardKey) (address : List Nat) : Trace → Walk
    | .atom | .var _ => .empty
    | .children xs => schedules own site test address 0 xs
    | .call name args => .pair (schedules own site test address 0 args)
        (if name = own then .site (site address args) else .empty)
    | .conditional g a b =>
      .ite (schedule own site test (0::address) g) (test (0::address) g)
        (schedule own site test (1::address) a) (schedule own site test (2::address) b)
    | .local _ rhs b => .pair (schedule own site test (0::address) rhs) (schedule own site test (1::address) b)
  def schedules (own : Name) (site : List Nat → List Trace → Call)
      (test : List Nat → Trace → GuardKey) (address : List Nat) (i : Nat) : List Trace → Walk
    | [] => .empty
    | x::xs => .pair (schedule own site test (i::address) x) (schedules own site test address (i+1) xs)
end

theorem original_rank (model : Interprets table v seq)
    (ok : project names params fuel env original = some lowered)
    (source : observed names params fuel env original = some trace)
    (checked : Walk.check table (schedule own site test [] (view lowered)) = true)
    (occurs : Reach v call (schedule own site test [] trace)) :
    ((measures v seq call).2 + 1).toNat < ((measures v seq call).1 + 1).toNat := by
  have e := projection_exact names params fuel env original ok
  rw [source] at e
  rw [Option.some.inj e] at occurs
  exact walk_decreases model checked occurs

end NativeProof.CountdownProjection
