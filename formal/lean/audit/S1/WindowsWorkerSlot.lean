import CooperativeLife

/-! One Windows worker at the critical sections in windows/scheduler.h.
    A join reserves the buffer before waiting on the thread. The worker
    can publish its result between reservation and removal. The projection
    to the cooperative model counts a return when both parties are present.
    A debt records precisely what has yet to be copied by the joiner. -/
namespace Makoto.S1.Cooperative.Lifecycle.Windows
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {V : Type}

/-- One non-root identity. The owner is ghost state from the source right.
    The joiner's id names the thread holding the local pointer across the
    wait. The presence of a result represents the done flag. -/
structure Row (V : Type) where
  owner : Option Nat := none
  detached : Bool := false
  joined : Option Nat := none
  result : Option V := none

abbrev Slot (V : Type) := Option (Row V)

inductive Event (V : Type) where
  | transfer (i j : Nat)
  | reserve (i : Nat)
  | detach (i : Nat)
  | finish (v : V)
  | collect (i : Nat)

inductive Effect (V : Type) where
  | keep
  | copy (i : Nat) (v : V)
  | drop (v : V)

/-- Removal transfers the value to the unique disposer. A copy models the
    caller accepting the return value, including a zero-sized result.
    Collection is the successful wait path. No time or wakeup is inferred. -/
def step : Slot V → Event V → Option (Slot V × Effect V)
  | none, _ => none
  | some t, .transfer i j =>
    if t.owner == some i then some (some {t with owner := some j}, .keep) else none
  | some t, .reserve i =>
    if t.owner == some i && !t.detached && t.joined.isNone then
      some (some {t with owner := none, joined := some i}, .keep)
    else none
  | some t, .detach i =>
    if t.owner == some i && !t.detached && t.joined.isNone then
      match t.result with
      | some v => some (none,.drop v)
      | none => some (some {t with owner := none, detached := true}, .keep)
    else none
  | some t, .finish v =>
    if t.result.isSome then none
    else if t.detached then some (none,.drop v)
    else some (some {t with result := some v}, .keep)
  | some t, .collect i =>
    if t.joined == some i then t.result.map (fun v => (none,.copy i v)) else none

def project : Event V → Option (Command V)
  | .transfer i j => some (.transfer i j)
  | .reserve i => some (.join i)
  | .detach i => some (.detach i)
  | .finish v => some (.finish v)
  | .collect _ => none

def response (s : Slot V) (a : Event V) : Reply V :=
  match s, a with
  | some t, .reserve i =>
    match t.result with
    | some v => .returned i v
    | none => .blocked
  | some t, .finish v =>
    match t.joined with
    | some i => .returned i v
    | none => .unit
  | _, _ => .unit

def sent : Reply V → Option (Nat × V)
  | .returned i v => some (i,v)
  | _ => none

def copied : Effect V → Option (Nat × V)
  | .copy i v => some (i,v)
  | _ => none

def stored (s : Slot V) : Option V := s.bind Row.result

def produced : Event V → Option V
  | .finish v => some v
  | _ => none

def removed : Effect V → Option V
  | .keep => none
  | .copy _ v | .drop v => some v

inductive Match : Slot V → Phase V → Option (Nat × V) → Prop where
  | live (i) : Match (some {owner := some i}) (.live i) none
  | done (i v) : Match (some {owner := some i, result := some v}) (.done i v) none
  | waiting (i) : Match (some {joined := some i}) (.waiting i) none
  | detached : Match (some {detached := true}) .detached none
  | owed (i v) : Match (some {joined := some i, result := some v}) .gone (some (i,v))
  | gone : Match none .gone none

variable {s t : Slot V} {p q : Phase V} {debt : Option (Nat × V)}
  {a : Event V} {e : Effect V}

/-- Each step implements one protocol action, except the physical removal
    after a join, which settles the outstanding delivery without a second
    abstract return. Both accounting identities preserve exact values. -/
theorem simulate (h : Match s p debt) (go : step s a = some (t,e)) :
    ∃ q due log, Match t q due ∧ History (fields p) log (fields q) ∧
      log.map Prod.fst = (project a).toList ∧
      debt.toList ++ log.filterMap (fun x => sent x.2) = (copied e).toList ++ due.toList ∧
      (stored s).toList ++ (produced a).toList = (removed e).toList ++ (stored t).toList := by
  let log := ((project a).map (fun c => (c, response s a))).toList
  cases h <;> cases a <;> simp [step] at go
  all_goals try split at go <;> simp at go
  all_goals first | (obtain ⟨rfl,rfl,rfl⟩ := go) | (obtain ⟨rfl,rfl⟩ := go)
  all_goals
    refine ⟨_,_,log,
      by constructor,?_,?_,?_,?_⟩
    · first
      | exact History.nil _
      | refine History.step ?_ (.nil _)
        simp [process,fields,response]
    all_goals rfl

def begin : Command V → Event V
  | .transfer i j => .transfer i j
  | .join i => .reserve i
  | .detach i => .detach i
  | .finish v => .finish v

/-- Includes the refused commands. No new transfer or consuming operation
    is possible in the interval between publication and collection. -/
theorem enabled (h : Match s p debt) (c : Command V) :
    (step s (begin c)).isSome = (process (fields p) c).isSome := by
  cases h <;> cases c <;> simp [process,fields,step,begin] <;> split <;> rfl

/-- The outstanding debt can be settled only by the reserving joiner.
    This statement is about the transition following a successful wait. -/
theorem collection (h : Match s p debt) (i : Nat) :
    step s (.collect i) = debt.bind (fun d =>
      if d.1 == i then some (none,.copy i d.2) else none) := by
  cases h <;> simp [step] <;> split <;> simp_all

theorem reserved (i j : Nat) (v : V) :
    let waiting : Slot V := some {joined := some i}
    let ready : Slot V := some {joined := some i, result := some v}
    step waiting (.collect i) = none ∧ step waiting (.detach j) = none ∧
    step ready (.reserve j) = none ∧ step ready (.detach j) = none ∧
    step ready (.finish v) = none ∧ step ready (.collect i) = some (none,.copy i v) ∧
    step (none : Slot V) (.collect i) = none := by
  simp [step]

#print axioms simulate
#print axioms enabled
#print axioms collection
#print axioms reserved
end Makoto.S1.Cooperative.Lifecycle.Windows
