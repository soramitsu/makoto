import Cooperative

/-! The trace of a single spawned identity. The reference interpreter
    stores the result, detach flag and suspended joiner in different
    records. The right is ghost state supplied by call-site ownership. -/
namespace Makoto.S1.Cooperative.Lifecycle
set_option autoImplicit false

inductive Command (V : Type) where
  | transfer (owner dest : Nat)
  | join (owner : Nat)
  | detach (owner : Nat)
  | finish (v : V)

inductive Reply (V : Type) where
  | unit
  | blocked
  | returned (target : Nat) (v : V)

structure Records (V : Type) where
  right : Option Nat := none
  existsNow : Bool := true
  detached : Bool := false
  waiter : Option Nat := none
  result : Option V := none

variable {V : Type}

/-- The guard for a consuming action is exactly the unique legal owner.
    There is no such dynamic field in Rust. The other fields determine
    whether the result is reaped, retained, dropped or delivered. -/
def process (r : Records V) : Command V → Option (Records V × Reply V)
  | .transfer i j =>
    if r.right == some i then some ({r with right := some j},.unit) else none
  | .join i =>
    if r.right == some i && r.existsNow then
      match r.result with
      | some v => some (⟨none,false,false,none,none⟩,.returned i v)
      | none => some ({r with right := none, waiter := some i},.blocked)
    else none
  | .detach i =>
    if r.right == some i && r.existsNow then
      if r.result.isSome then some (⟨none,false,false,none,none⟩,.unit)
      else some ({r with right := none, detached := true},.unit)
    else none
  | .finish v =>
    if r.existsNow && r.result.isNone then
      match r.waiter with
      | some j => some (⟨none,false,false,none,none⟩,.returned j v)
      | none => if r.detached then some (⟨none,false,false,none,none⟩,.unit)
                else some ({r with result := some v},.unit)
    else none

inductive Phase (V : Type) where
  | live (i : Nat)
  | done (i : Nat) (v : V)
  | waiting (i : Nat)
  | detached
  | gone

def fields : Phase V → Records V
  | .live i => { right := some i }
  | .done i v => { right := some i, result := some v }
  | .waiting i => { waiter := some i }
  | .detached => { detached := true }
  | .gone => { existsNow := false }

/-- Abstract protocol. Only a single finish and a single consuming call
    can commute, and a detached worker has no recipient. -/
def protocol : Phase V → Command V → Option (Phase V × Reply V)
  | .live i, .transfer j k => if i == j then some (.live k,.unit) else none
  | .done i v, .transfer j k => if i == j then some (.done k v,.unit) else none
  | .live i, .join j => if i == j then some (.waiting j,.blocked) else none
  | .done i v, .join j => if i == j then some (.gone,.returned j v) else none
  | .live i, .detach j => if i == j then some (.detached,.unit) else none
  | .done i _, .detach j => if i == j then some (.gone,.unit) else none
  | .live i, .finish v => some (.done i v,.unit)
  | .waiting i, .finish v => some (.gone,.returned i v)
  | .detached, .finish _ => some (.gone,.unit)
  | _,_ => none

theorem simulation (p : Phase V) (act : Command V) :
    process (fields p) act = (protocol p act).map (fun (q,o) => (fields q,o)) := by
  cases p <;> cases act <;> simp [fields,process,protocol] <;> split <;> rfl

def right : Phase V → Nat
  | .live _ | .done .. => 1
  | _ => 0

def pending : Phase V → Nat
  | .live _ | .waiting _ | .detached => 1
  | _ => 0

def custody : Phase V → Nat
  | .live _ | .done .. | .waiting _ => 1
  | _ => 0

def consumes : Command V → Nat
  | .join _ | .detach _ => 1
  | _ => 0

def finishes : Command V → Nat
  | .finish _ => 1
  | _ => 0

def releases : Command V × Reply V → Nat
  | (.detach _, _) | (_, .returned ..) => 1
  | _ => 0

theorem balance {p q : Phase V} {act : Command V} {o : Reply V}
    (ok : protocol p act = some (q,o)) :
    consumes act + right q = right p ∧ finishes act + pending q = pending p ∧
    releases (act,o) + custody q = custody p := by
  cases p <;> cases act <;> simp [protocol] at ok
  all_goals try split at ok <;> simp at ok
  all_goals first | (obtain ⟨_,rfl,rfl⟩ := ok) | (obtain ⟨rfl,rfl⟩ := ok)
  all_goals subst_vars
  all_goals simp [consumes,finishes,right,pending,custody,releases]

inductive History : Records V → List (Command V × Reply V) → Records V → Prop where
  | nil (r) : History r [] r
  | step {r m t a o es} : process r a = some (m,o) → History m es t → History r ((a,o)::es) t

/-- For an arbitrary trace, no second transfer out of an already
    consumed right, no double return, no second finish. -/
theorem conservation {p : Phase V} {r : Records V} {es : List (Command V × Reply V)}
    (run : History (fields p) es r) :
    ∃ q, r = fields q ∧
      (es.map (fun x => consumes x.1)).sum + right q = right p ∧
      (es.map (fun x => finishes x.1)).sum + pending q = pending p ∧
      (es.map releases).sum + custody q = custody p := by
  induction es generalizing p with
  | nil =>
    cases run
    exact ⟨p,by simp⟩
  | cons hd tl ih =>
    cases run with
    | step ok rest =>
      rw [simulation] at ok
      obtain ⟨⟨m,out⟩,done,h⟩ := Option.map_eq_some_iff.mp ok
      cases h
      obtain ⟨q,endState,x,y,z⟩ := ih rest
      obtain ⟨a,b,c⟩ := balance done
      refine ⟨q,endState,?_⟩
      simp only [List.map_cons,List.sum_cons]
      omega

theorem joinRace (i : Nat) (v : V) :
    process (fields (.live i)) (.finish v) = some (fields (.done i v),.unit) ∧
    process (fields (.done i v)) (.join i) = some (fields .gone,.returned i v) ∧
    process (fields (.live i)) (.join i) = some (fields (.waiting i),(.blocked : Reply V)) ∧
    process (fields (.waiting i)) (.finish v) = some (fields .gone,.returned i v) := by
  simp [simulation,protocol]

theorem detachRace (i : Nat) (v : V) :
    process (fields (.live i)) (.detach i) = some (fields .detached,(.unit : Reply V)) ∧
    process (fields .detached) (.finish v) = some (fields .gone,.unit) ∧
    process (fields (.done i v)) (.detach i) = some (fields .gone,.unit) := by
  simp [simulation,protocol]

theorem payload {p : Phase V} {c : Command V} {r : Records V} {i : Nat} {v : V}
    (h : process (fields p) c = some (r,.returned i v)) :
    r = fields .gone ∧
    ((p = .done i v ∧ c = .join i) ∨ (p = .waiting i ∧ c = .finish v)) := by
  rw [simulation] at h
  cases p <;> cases c <;> simp [protocol] at h
  all_goals try split at h <;> simp at h
  all_goals simp_all

#print axioms simulation
#print axioms balance
#print axioms conservation
#print axioms joinRace
#print axioms detachRace
#print axioms payload
end Makoto.S1.Cooperative.Lifecycle

