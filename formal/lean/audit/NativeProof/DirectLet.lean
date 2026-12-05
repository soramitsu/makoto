import audit.NativeProof.BinderTrace

namespace NativeProof.DirectLet
open BinderRead BinderTrace

abbrev Bound := Nat → Option (Nat × Kind)
abbrev Locals := Nat → Option Val

inductive Expr where
  | var (id : Nat)
  | unsupported
  | letE (id : Nat) (carrier : Kind) (rhs body : Expr)

inductive Error where | invalid | unsupported
  deriving DecidableEq

def put (f : Nat → α) (id : Nat) (v : α) : Nat → α := fun j => if j = id then v else f j

def carrier : Val → Kind
  | .int _ => .int | .bool _ => .bool | .prop _ => .prop | .list el _ => .list el

def errorOf (bound : Bound) (id : Nat) : Error :=
  if (bound id).map Prod.snd = some .other then .unsupported else .invalid

/-- Scope is local to the body. Reads from either child mutate shared storage,
even when an enclosing let ultimately returns an error. -/
def run (bound : Bound) (cap : Nat) (locals : Locals) (s : State) : Expr → State × Except Error Val
  | .var id =>
    match read locals bound cap id s with
    | none => (s,.error (errorOf bound id))
    | some (out,v) => (out,.ok v)
  | .unsupported => (s,.error .unsupported)
  | .letE id k rhs body =>
    let (mid,r) := run bound cap locals s rhs
    match r with
    | .error e => (mid,.error e)
    | .ok v =>
      if carrier v = k ∧ locals id = none ∧ bound id = none then
        run bound cap (put locals id (some v)) mid body
      else (mid,.error .invalid)

/-- The source interpretation uses the actual result of the initializer, in
the incoming environment, as the meaning of the new variable in the body. -/
def denote (env : Nat → Source α) : Expr → Option (Source α)
  | .var id => some (env id)
  | .unsupported => none
  | .letE id k rhs body => do
    let x ← denote env rhs
    if kind x = k then denote (put env id x) body else none

structure Advance (s out : State) : Prop where
  width : out.width = s.width
  appended : ∃ extra, out.used = s.used ++ extra
  retained : ∀ (i : Nat) (node : ScalarNodes.Node (List Int)), s.arena.nodes[i]? = some node →
    out.arena.nodes[i]? = some node

theorem Advance.refl (s : State) : Advance s s := ⟨rfl,⟨[],by simp⟩,fun _ _ h => h⟩

theorem Advance.trans (first : Advance s mid) (second : Advance mid out) : Advance s out := by
  obtain ⟨xs,hx⟩ := first.appended
  obtain ⟨ys,hy⟩ := second.appended
  exact ⟨second.width.trans first.width,⟨xs++ys,by simp [hy,hx]⟩,
    fun i q h => second.retained i q (first.retained i q h)⟩

def Stable (rho : Nat → Source α) (s : State) (v : Val) (x : Source α) : Prop :=
  ∀ tail m, Truth s rho tail m → Represents (words s rho tail) m v x

theorem stable_after (advance : Advance s out) (prior : Stable rho s v x) : Stable rho out v x := by
  obtain ⟨more,h⟩ := advance.appended
  intro tail m truth
  have eqn : words out rho tail = words s rho (more.map (encoding ∘ rho) ++ tail) := by
    simp [words,h]
  rw [eqn]
  apply prior
  intro i q old
  simpa only [← eqn] using truth i q (advance.retained i q old)

private theorem carrier_of_rep {xs : List Int} {m : Nat → Bool} (v : Val) (x : Source α)
    (ok : Represents xs m v x) : carrier v = kind x := by
  cases v <;> cases x <;> simp_all [Represents,kind,carrier]

/-- Successful variable lookup advances both the dense storage and the arena.
In particular a value already saved in a lexical slot survives later reads. -/
theorem read_advance (s : State) (locals : Locals) (bound : Bound) (id cap : Nat)
    (wf : StructuralIntern.WellFormed s.arena) (h : read locals bound cap id s = some (out,v)) :
    Advance s out := by
  cases atLocal : locals id with
  | some w =>
    rw [local_read _ _ _ _ _ _ atLocal] at h; cases h; exact .refl _
  | none =>
    cases atBound : bound id with
    | none => rw [missing_refused _ _ _ _ _ atLocal atBound] at h; contradiction
    | some pair =>
      obtain ⟨p,t⟩ := pair
      by_cases bad : t = .other
      · subst t; rw [unsupported_refused _ _ _ _ _ _ atLocal atBound] at h; contradiction
      cases cached : s.cache p with
      | some w => rw [cached_read _ _ _ _ _ _ _ _ atLocal atBound bad cached] at h; cases h; exact .refl _
      | none =>
        by_cases room : s.used.length < cap
        · rw [fresh_read _ _ _ _ _ _ _ atLocal atBound bad cached room] at h
          let q := ScalarNodes.Node.atom (cells s.width s.used.length)
          have old := (StructuralIntern.insert_add s.arena wf q (by simp [q,StructuralIntern.InRange,ScalarNodes.refs])).2.2.1
          cases t <;> simp [fresh,BinderReadSource.boolResult,BinderReadSource.recordActualGate] at h <;>
            obtain ⟨rfl,rfl⟩ := h <;> exact ⟨rfl,⟨[p],rfl⟩,by first | exact old | exact fun _ _ hh => hh⟩
        · simp [BinderRead.read,atLocal,atBound,bad,cached,BinderReadSource.capExclusive,Nat.le_of_not_gt room] at h; cases h

structure LocalsOK (rho env : Nat → Source α) (bound : Bound) (s : State) (l : Locals) : Prop where
  value : ∀ id v, l id = some v → Stable rho s v (env id)
  tag : ∀ id v, l id = some v → carrier v = kind (env id)
  shape : ∀ id v, l id = some v → widthOK s.width v
  free : ∀ id p t, l id = none → bound id = some (p,t) → env id = rho p

theorem LocalsOK.advance (ok : LocalsOK rho env bound s l) (a : Advance s out) :
    LocalsOK rho env bound out l where
  value := fun id v h => stable_after a (ok.value id v h)
  tag := ok.tag
  shape := fun id v h => a.width ▸ ok.shape id v h
  free := ok.free

theorem LocalsOK.bind {rho env : Nat → Source α} (ok : LocalsOK rho env bound s l) (id : Nat) (v : Val) (x : Source α)
    (sv : Stable rho s v x) (tag : carrier v = kind x) (sh : widthOK s.width v) :
    LocalsOK rho (put env id x) bound s (put l id (some v)) := by
  constructor
  · intro j w hit; by_cases eq : j=id
    · subst j; simp [put] at hit ⊢; exact hit ▸ sv
    · simpa [put,eq] using ok.value j w (by simpa [put,eq] using hit)
  · intro j w hit; by_cases eq : j=id
    · subst j; simp [put] at hit ⊢; exact hit ▸ tag
    · simpa [put,eq] using ok.tag j w (by simpa [put,eq] using hit)
  · intro j w hit; by_cases eq : j=id
    · subst j; simp [put] at hit; exact hit ▸ sh
    · exact ok.shape j w (by simpa [put,eq] using hit)
  · intro j p t absent found; by_cases eq : j=id
    · subst j; simp [put] at absent
    · simpa [put,eq] using ok.free j p t (by simpa [put,eq] using absent) found

structure Correct (n cap : Nat) (rho env : Nat → Source α) (s : State) (e : Expr)
    (out : State) (result : Except Error Val) : Prop where
  continued : Invariant n cap rho out
  advance : Advance s out
  resultOK : ∀ v, result = .ok v → ∃ x, denote env e = some x ∧
    Stable rho out v x ∧ carrier v = kind x ∧ widthOK out.width v

private theorem cache_of_read (s : State) (l : Locals) (b : Bound) (id cap p : Nat) (t : Kind)
    (v : Val) (loc : l id = none) (found : b id = some (p,t))
    (h : read l b cap id s = some (out,v)) : out.cache p = some v := by
  by_cases bad : t = .other
  · subst t; rw [unsupported_refused _ _ _ _ _ _ loc found] at h; contradiction
  cases seen : s.cache p with
  | some w => rw [cached_read _ _ _ _ _ _ _ _ loc found bad seen] at h; cases h; exact seen
  | none =>
    by_cases room : s.used.length < cap
    · rw [fresh_read _ _ _ _ _ _ _ loc found bad seen room] at h
      exact (cache_added _ _ _ _ _ h).1
    · simp [BinderRead.read,loc,found,bad,seen,BinderReadSource.capExclusive,Nat.le_of_not_gt room] at h; cases h

private theorem read_result (s : State) (rho env : Nat → Source α) (l : Locals) (b : Bound)
    (id n cap : Nat) (inv : Invariant n cap rho s) (decl : Declarations b n rho)
    (ok : LocalsOK rho env b s l) (h : read l b cap id s = some (out,v)) :
    Stable rho out v (env id) ∧ carrier v = kind (env id) ∧ widthOK out.width v := by
  cases loc : l id with
  | some w =>
    rw [local_read _ _ _ _ _ _ loc] at h; cases h
    exact ⟨ok.value _ _ loc,ok.tag _ _ loc,ok.shape _ _ loc⟩
  | none =>
    cases found : b id with
    | none => rw [missing_refused _ _ _ _ _ loc found] at h; contradiction
    | some pair =>
      obtain ⟨p,t⟩ := pair
      have val : Stable rho out v (env id) := by
        rw [ok.free _ _ _ loc found]
        exact nonlocal_value _ _ _ _ _ inv _ _ decl loc found h
      have inv' := (after_read _ _ _ _ _ inv _ _ decl h).1
      have cached := cache_of_read _ _ _ _ _ _ _ _ loc found h
      have tag : carrier v = kind (env id) := by
        -- A backward graph has a joint Boolean valuation for every storage.
        have ⟨m,truth⟩ := BinderTrace.realizable
          (fun r => decide (0 ≤ NativeProof.value (Prefix.rowOf r) (words out rho []))) _
          inv'.arena.backwards
        exact carrier_of_rep _ _ (val [] m truth)
      exact ⟨val,tag,inv'.cache_width _ _ cached⟩

theorem run_sound (e : Expr) (bound : Bound) (cap n : Nat) (rho : Nat → Source α)
    (decl : Declarations bound n rho) (l : Locals) (s : State) (env : Nat → Source α)
    (inv : Invariant n cap rho s) (ok : LocalsOK rho env bound s l) :
    Correct n cap rho env s e (run bound cap l s e).1 (run bound cap l s e).2 := by
  induction e generalizing l s env with
  | unsupported => exact ⟨inv,.refl _,by simp [run]⟩
  | var id =>
    cases h : read l bound cap id s with
    | none => exact ⟨by simpa [run,h] using inv, by simpa [run,h] using Advance.refl s,by simp [run,h]⟩
    | some pair =>
      obtain ⟨out,v⟩ := pair
      simp only [run,h]
      obtain ⟨valid,_⟩ := after_read _ _ _ _ _ inv _ _ decl h
      refine ⟨valid,read_advance _ _ _ _ _ inv.arena h,?_⟩
      intro w hit
      cases hit
      exact ⟨env id,rfl,read_result _ _ _ _ _ _ _ _ inv decl ok h⟩
  | letE id k rhs body ihR ihB =>
    generalize rhsEq : run bound cap l s rhs = pair
    obtain ⟨mid,r⟩ := pair
    have hr := ihR l s env inv ok
    rw [rhsEq] at hr
    simp only [run,rhsEq]
    cases r with
    | error why => exact ⟨hr.continued,hr.advance,by simp⟩
    | ok val =>
      simp only
      split
      next guards =>
        obtain ⟨x,src,valRep,tag,sh⟩ := hr.resultOK val rfl
        have hb := ihB (put l id (some val)) mid (put env id x) hr.continued
          ((ok.advance hr.advance).bind id val x valRep tag sh)
        refine ⟨hb.continued,hr.advance.trans hb.advance,?_⟩
        intro w got
        obtain ⟨y,bodySem,wRep,wtag,wshape⟩ := hb.resultOK w got
        have typed : kind x = k := tag.symm.trans guards.1
        exact ⟨y,by simpa [denote,src,typed] using bodySem,wRep,wtag,wshape⟩
      next refused => exact ⟨hr.continued,hr.advance,by simp⟩

/-- Substituting a fresh compiler ID and then removing it recovers the input
local map exactly, regardless of the success or failure of the body's run. -/
theorem cleanup (l : Locals) (id : Nat) (v : Val) (fresh : l id = none) :
    put (put l id (some v)) id none = l := by
  funext j
  by_cases h : j = id
  · subst j; simp [put,fresh]
  · simp [put,h]

/-- Execute explicit insert/remove as in Rust. Return the local map even
on failure so the comparison covers every exit, including nested errors. -/
def runMutable (b : Bound) (cap : Nat) (l : Locals) (s : State) : Expr → Locals × (State × Except Error Val)
  | .var id => (l,run b cap l s (.var id))
  | .unsupported => (l,run b cap l s .unsupported)
  | .letE id k rhs body =>
    let (rl,mid,r) := runMutable b cap l s rhs
    match r with
    | .error why => (rl,mid,.error why)
    | .ok v =>
      if carrier v = k ∧ rl id = none ∧ b id = none then
        let (bl,ans) := runMutable b cap (put rl id (some v)) mid body
        (put bl id none,ans)
      else (rl,mid,.error .invalid)

theorem scope_restored (e : Expr) (b : Bound) (cap : Nat) (l : Locals) (s : State) :
    runMutable b cap l s e = (l,run b cap l s e) := by
  induction e generalizing s l with
  | var | unsupported => rfl
  | letE id k rhs body rh bh =>
    simp only [runMutable,rh,run]
    cases result : run b cap l s rhs with
    | mk mid r =>
      cases r with
      | error => rfl
      | ok v =>
        simp only
        split
        next guard =>
          rw [bh]
          simp [cleanup l id v guard.2.1]
        next => rfl

/-- This trace is derived from syntax. It includes every completed lookup in
the initializer and the evaluated part of the body, including prefixes of a
rejected term. A variable read that fails does not modify the cache or graph. -/
def requests (b : Bound) (cap : Nat) (l : Locals) (s : State) : Expr → List Request
  | .var id => if (read l b cap id s).isSome then [.lookup id l] else []
  | .unsupported => []
  | .letE id k rhs body =>
    let before := requests b cap l s rhs
    match run b cap l s rhs with
    | (mid,.ok v) =>
      if carrier v = k ∧ l id = none ∧ b id = none then
        before ++ requests b cap (put l id (some v)) mid body
      else before
    | (_,.error _) => before

private theorem run_append (b : Bound) (cap : Nat) (s mid : State) (first last : List Request)
    (ok : BinderTrace.run b cap s first = some mid) :
    BinderTrace.run b cap s (first ++ last) = BinderTrace.run b cap mid last := by
  induction first generalizing s with
  | nil => cases ok; rfl
  | cons req left ih =>
    cases req with
    | lookup id l =>
      cases hit : read l b cap id s with
      | none => simp [BinderTrace.run,hit] at ok
      | some pair =>
        simpa [BinderTrace.run,hit] using ih pair.1 (by simpa [BinderTrace.run,hit] using ok)
    | node q =>
      simp only [BinderTrace.run] at ok
      split at ok
      next ready =>
        simpa [BinderTrace.run,ready] using ih _ ok
      next => contradiction

theorem retained_trace (e : Expr) (b : Bound) (cap : Nat) (l : Locals) (s : State) :
    BinderTrace.run b cap s (requests b cap l s e) = some (run b cap l s e).1 := by
  induction e generalizing s l with
  | unsupported => rfl
  | var id =>
    cases h : read l b cap id s with
    | none => simp [requests,run,h,BinderTrace.run]
    | some p => simp [requests,run,h,BinderTrace.run]
  | letE id k rhs body rh bh =>
    cases h : run b cap l s rhs with
    | mk mid r =>
      have prior := rh l s
      rw [h] at prior
      cases r with
      | error => simpa [requests,run,h] using prior
      | ok v =>
        by_cases ready : carrier v=k ∧ l id=none ∧ b id=none
        · simp [requests,run,h,ready,run_append _ _ _ _ _ _ prior,bh]
        · simpa [requests,run,h,ready] using prior

theorem run_width (e : Expr) (b : Bound) (cap n : Nat) (rho : Nat → Source α)
    (decl : Declarations b n rho) (l : Locals) (s : State) (inv : Invariant n cap rho s)
    (shape : ∀ id v, l id = some v → widthOK s.width v) (out : State) (v : Val)
    (done : run b cap l s e = (out,.ok v)) : widthOK out.width v := by
  induction e generalizing l s out v with
  | unsupported => cases done
  | var id =>
    cases h : read l b cap id s with
    | none => simp [run,h] at done
    | some pair =>
      obtain ⟨next,w⟩ := pair
      simp [run,h] at done
      obtain ⟨rfl,rfl⟩ := done
      cases loc : l id with
      | some localVal =>
        rw [local_read _ _ _ _ _ _ loc] at h; cases h; exact shape _ _ loc
      | none =>
        cases found : b id with
        | none => rw [missing_refused _ _ _ _ _ loc found] at h; contradiction
        | some pair =>
          obtain ⟨p,t⟩ := pair
          exact (after_read _ _ _ _ _ inv _ _ decl h).1.cache_width _ _ (cache_of_read _ _ _ _ _ _ _ _ loc found h)
  | letE id k rhs body rh bh =>
    cases h : run b cap l s rhs with
    | mk mid r =>
      cases r with
      | error => simp [run,h] at done
      | ok w =>
        have traced := retained_trace rhs b cap l s
        rw [h] at traced
        have middle := (trace _ _ _ _ _ decl s mid inv traced).1
        have widths : mid.width = s.width := middle.width.trans inv.width.symm
        have first := rh l s inv shape mid w h
        simp only [run,h] at done
        split at done
        next =>
          apply bh _ mid middle _ out v done
          intro j val hit
          by_cases eq : j=id
          · subst j; simp [put] at hit; exact hit ▸ first
          · rw [widths]; exact shape _ _ (by simpa [put,eq] using hit)
        next => cases done

end NativeProof.DirectLet
