import audit.NativeProof.ScopedPremises

namespace NativeProof.ScopedVisits
open BinderRead DirectLet

def maxTerms : Nat := 4096
def maxDepth : Nat := 128

/-- Each entry records the state immediately before the production visit.
The terminal state includes all reads performed before a scoped exit. -/
inductive Trace (α : Type) where
  | done (state : State) (result : α)
  | enter (state : State) (depth : Nat) (next : Trace α)

def Trace.bind (t : Trace α) (f : State → α → Trace β) : Trace β :=
  match t with
  | .done s v => f s v
  | .enter s d next => .enter s d (next.bind f)

def finish : Trace α → State × α
  | .done s v => (s,v)
  | .enter _ _ tail => finish tail

theorem finish_bind (t : Trace α) (f : State → α → Trace β) :
    finish (t.bind f) = finish (f (finish t).1 (finish t).2) := by
  induction t with
  | done => rfl
  | enter _ _ _ ih => exact ih

def depths : Trace α → List Nat
  | .done _ _ => []
  | .enter _ d tail => d :: depths tail

def entryAt : Trace α → Nat → Option (State × Nat)
  | .done _ _, _ => none
  | .enter s d _, 0 => some (s,d)
  | .enter _ _ tail, i+1 => entryAt tail i

/-- A failed charge still increments the counter. The state at that entry
already includes earlier visits, but its own term has not been dispatched. -/
def meter (t : Trace α) (count : Nat) : Nat × State × Option α :=
  match t with
  | .done s v => (count,s,some v)
  | .enter s d tail =>
    if count+1 ≤ maxTerms ∧ d ≤ maxDepth then meter tail (count+1) else (count+1,s,none)

def Fits (t : Trace α) (count : Nat) : Prop :=
  count + (depths t).length ≤ maxTerms ∧ ∀ d ∈ depths t, d ≤ maxDepth

private theorem fits_cons (s : State) (d count : Nat) (tail : Trace α) :
    Fits (.enter s d tail) count ↔
      (count+1 ≤ maxTerms ∧ d ≤ maxDepth) ∧ Fits tail (count+1) := by
  simp only [Fits,depths,List.length_cons,List.mem_cons,forall_eq_or_imp]
  constructor
  · rintro ⟨size,level,rest⟩
    exact ⟨⟨by omega,level⟩,by omega,rest⟩
  · rintro ⟨⟨_,level⟩,size,rest⟩
    exact ⟨by omega,level,rest⟩

/-- Exact inclusive bounds apply to the visited prefix, including exits on an
unsupported initializer or an invalid binding. -/
theorem completes_iff (t : Trace α) (count : Nat) (within : count ≤ maxTerms) :
    (meter t count).2.2.isSome = true ↔ Fits t count := by
  induction t generalizing count with
  | done => simpa [Fits,depths,meter] using within
  | enter s d tail ih =>
    rw [fits_cons]
    by_cases available : count+1 ≤ maxTerms ∧ d ≤ maxDepth
    · simpa [meter,available] using ih (count+1) available.1
    · simp [meter,available]

theorem completed (t : Trace α) (count : Nat) (fit : Fits t count) :
    meter t count = (count + (depths t).length,(finish t).1,some (finish t).2) := by
  induction t generalizing count with
  | done => simp [meter,finish,depths]
  | enter s d tail ih =>
    obtain ⟨available,rest⟩ := (fits_cons s d count tail).mp fit
    simpa [meter,available,depths,finish,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using ih (count+1) rest

/-- An earlier eligible entry spends one visit even when a later one fails.
The ineligible entry reports its own state before any of its reads occur. -/
theorem first_failure (t : Trace α) (count : Nat) (within : count ≤ maxTerms)
    (noRoom : ¬ Fits t count) :
    ∃ (before : List Nat) (bad : Nat) (rest : List Nat) (s : State),
      depths t = before ++ bad :: rest ∧
      entryAt t before.length = some (s,bad) ∧
      (∀ d ∈ before, d ≤ maxDepth) ∧ count + before.length ≤ maxTerms ∧
      (maxTerms < count + before.length + 1 ∨ maxDepth < bad) ∧
      meter t count = (count + before.length + 1,s,none) := by
  induction t generalizing count with
  | done => exact False.elim (noRoom ⟨by simpa [depths] using within, by simp [depths]⟩)
  | enter s d tail ih =>
    by_cases available : count+1 ≤ maxTerms ∧ d ≤ maxDepth
    · have late : ¬ Fits tail (count+1) := fun h => noRoom ((fits_cons s d count tail).mpr ⟨available,h⟩)
      obtain ⟨pre,bad,rest,state,split,entry,levels,size,limit,stopped⟩ := ih (count+1) available.1 late
      refine ⟨d::pre,bad,rest,state,by simp [depths,split],entry,?_,?_,?_,?_⟩
      · simpa using And.intro available.2 levels
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega
      · simpa [meter,available,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using stopped
    · exact ⟨[],d,depths tail,s,rfl,rfl,by simp,by simpa using within,by simp; omega,by simp [meter,available]⟩

/-- The next entries depend on the actual initializer result and binder guard.
The body uses the extended local map while later siblings use its caller's map. -/
def visits (bound : Bound) (cap : Nat) (l : Locals) (s : State) (d : Nat) :
    Expr → Trace (Except Error Val)
  | .var id => .enter s d (.done (run bound cap l s (.var id)).1 (run bound cap l s (.var id)).2)
  | .unsupported => .enter s d (.done s (.error .unsupported))
  | .letE id k rhs body =>
    .enter s d ((visits bound cap l s (d+1) rhs).bind fun mid r =>
      match r with
      | .error e => .done mid (.error e)
      | .ok v =>
        if carrier v = k ∧ l id = none ∧ bound id = none then
          visits bound cap (put l id (some v)) mid (d+1) body
        else .done mid (.error .invalid))

theorem erase_scoped (e : Expr) (bound : Bound) (cap : Nat) (l : Locals) (s : State) (d : Nat) :
    finish (visits bound cap l s d e) = run bound cap l s e := by
  induction e generalizing l s d with
  | var => rfl
  | unsupported => rfl
  | letE id k rhs body rh bh =>
    simp only [visits,finish,finish_bind,rh,run]
    cases h : run bound cap l s rhs with
    | mk mid result =>
      cases result with
      | error => rfl
      | ok val =>
        simp only
        split
        · apply bh
        · rfl

/-- Removing the resource check from an admitted scoped evaluation preserves
both its allocation state and its returned value or semantic error. -/
theorem scoped_completed (e : Expr) (bound : Bound) (cap : Nat) (l : Locals) (s : State) (d count : Nat)
    (fits : Fits (visits bound cap l s d e) count) :
    meter (visits bound cap l s d e) count =
      (count + (depths (visits bound cap l s d e)).length,
       (run bound cap l s e).1,some (run bound cap l s e).2) := by
  rw [completed _ _ fits,erase_scoped]

theorem finish_of_meter (t : Trace α) (start stop : Nat) (s : State) (v : α)
    (result : meter t start = (stop,s,some v)) : finish t = (s,v) := by
  induction t generalizing start with
  | done => cases result; rfl
  | enter state d tail ih =>
    by_cases available : start+1 ≤ maxTerms ∧ d ≤ maxDepth
    · exact ih (start+1) (by simpa [meter,available] using result)
    · simp [meter,available] at result

open BinderTrace TranslateRoots

def premises (b : Bound) (cap : Nat) (l : Locals) : List Expr → Nat → State →
    Option (Nat × State × List TranslateRoots.Result)
  | [], count, s => some (count,s,[])
  | e::es, count, s => do
    let (spent,mid,r) := meter (visits b cap l s 0 e) count
    let st := ScopedPremises.status (← r)
    if st = .failed then none else
      let (stop,out,rest) ← premises b cap l es spent mid
      return (stop,out,st::rest)

theorem erase_premises (b : Bound) (cap : Nat) (l : Locals) (es : List Expr) (start stop : Nat)
    (s out : State) (sts : List TranslateRoots.Result)
    (ok : premises b cap l es start s = some (stop,out,sts)) :
    ScopedPremises.scan b cap l es s = some (out,sts) := by
  induction es generalizing start s sts with
  | nil => cases ok; rfl
  | cons e es ih =>
    obtain ⟨spent,mid,res,hr⟩ : ∃ c s' r, meter (visits b cap l s 0 e) start = (c,s',r) := ⟨_,_,_,rfl⟩
    cases res with
    | none => simp [premises,hr] at ok
    | some v =>
      have runEq := finish_of_meter _ start spent mid v hr
      rw [erase_scoped] at runEq
      by_cases failed : ScopedPremises.status v = .failed
      · simp [premises,hr,failed] at ok
      · cases h : premises b cap l es spent mid with
        | none => simp [premises,hr,h] at ok
        | some triple =>
          obtain ⟨last,state,rest⟩ := triple
          obtain ⟨rfl,rfl,rfl⟩ : last = stop ∧ state = out ∧ ScopedPremises.status v :: rest = sts := by
            simpa [premises,hr,failed,h] using ok
          simp [ScopedPremises.scan,runEq,failed,ih spent mid rest h]

/-- One counter starts at zero before the claim. Every premise receives the
count and storage left by its predecessor, including an omitted premise. -/
def goal (b : Bound) (cap n : Nat) (claim : Expr) (es : List Expr) :
    Option (Nat × State × Nat × List TranslateRoots.Result) := do
  let (spent,mid,r) := meter (visits b cap (fun _ => none) (initial n cap) 0 claim) 0
  let .ok (.prop i) ← r | none
  let (count,out,sts) ← premises b cap (fun _ => none) es spent mid
  return (count,out,i,sts)

/-- A completed metered scoped traversal and an accepted kernel certificate
establish the original claim for every source assignment satisfying its premises. -/
theorem checked (b : Bound) (cap n : Nat) (rho env : Nat → Source α) (decl : Declarations b n rho)
    (names : ∀ id p t, b id = some (p,t) → env id = rho p)
    (claim : Expr) (es : List Expr) (count : Nat) (out : State) (root : Nat) (sts : List TranslateRoots.Result)
    (got : goal b cap n claim es = some (count,out,root,sts))
    (hold : ∀ e ∈ es, denote env e ≠ some (.proposition false))
    (cuts : Scheduler.Cuts) (hints : Scheduler.Hints) (fuel : Nat) (rows : Branches)
    (done : Scheduler.lower (DirectEquality.graph out.arena) (.accepted root) (ScopedPremises.asHyps sts)
      (ScopedEquality.lengths out) cuts hints (out.width-1) fuel (ScopedColumns.columns out.used) = .complete rows)
    (kernel : DirectAffineGoal.Kernel)
    (accepted : DirectAffineGoal.Accepted kernel (ScopedColumns.columns out.used).length rows) :
    denote env claim = some (.proposition true) := by
  let trace := visits b cap (fun _ => none) (initial n cap) 0 claim
  obtain ⟨spent,mid,res,hr⟩ : ∃ c m r, meter trace 0 = (c,m,r) := ⟨_,_,_,rfl⟩
  change meter (visits b cap (fun _ => none) (initial n cap) 0 claim) 0 = _ at hr
  cases res with
  | none => simp [goal,hr] at got
  | some v =>
    have first := finish_of_meter _ 0 spent mid v hr
    rw [erase_scoped] at first
    cases v with
    | error => simp [goal,hr] at got
    | ok v =>
      cases v with
      | int | bool | list => simp [goal,hr] at got
      | prop i =>
        cases h : premises b cap (fun _ => none) es spent mid with
        | none => simp [goal,hr,h] at got
        | some triple =>
          obtain ⟨endCount,state,rest⟩ := triple
          obtain ⟨rfl,rfl,rfl,rfl⟩ : endCount = count ∧ state = out ∧ i = root ∧ rest = sts := by
            simpa [goal,hr,h] using got
          exact ScopedPremises.checked b cap n rho env decl names claim es mid state i rest first
            (erase_premises _ _ _ _ _ _ _ _ _ h) hold cuts hints fuel rows done kernel accepted

end NativeProof.ScopedVisits
