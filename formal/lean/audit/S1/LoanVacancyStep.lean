import LoanVacancyRestore

/-! Execute the same scalar code with a concrete vacancy at every
outstanding exclusive whole-root transfer. A pop reads the actual vacant
saved frame. No original value or snapshot is passed to the interpreter. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Vacancy
open CoreVC.Native
set_option autoImplicit false
set_option maxHeartbeats 8000000

def held (a : Saved) : Saved := {a with base := erase a.plan.loans a.base}

def shadow (m : Memory) : Memory := ⟨m.current,m.saved.map held⟩

def physical (c : Config) : Config := ⟨c.scalar,shadow c.memory⟩

def Vacant (c : Config) : Prop :=
  ∀ a ∈ c.memory.saved, ∀ l ∈ a.plan.loans, direct l = true → a.base l.place.root = none

theorem empty (c : Config) : Vacant (physical c) := by
  intro a mem
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp mem
  exact fun _ member whole => vacant member whole

/-- Clear the whole roots after all argument reads and moves have
succeeded. Pop uses the original executable restoration function. -/
def perform (d : Sequence.Env) (r : Route) (o : Choice) (m : Memory) :
    Machine.Label → Option Memory
  | .push j xs => do
    let q := r m.current.id j xs
    let (base,entry) ← Mixed.prepare m.current.frame q
    return ⟨⟨q.id,entry⟩,⟨m.current.id,erase q.loans base,q,(j,xs)⟩ :: m.saved⟩
  | l => act d r o m l

def next (p : Schema.Program) (d : Sequence.Env) (r : Route) (o : Choice) (c : Config) :
    Option (Machine.Label × Config) := do
  let (l,b) ← Machine.step p c.scalar
  let m ← perform d r o c.memory l
  return (l,⟨b,m⟩)

variable {p : Schema.Program} {d : Sequence.Env} {r : Route} {o : Choice}
  {f g : Proc} {q : Mixed.Plan} {s out : Frame} {l : Machine.Label}
  {m u : Memory} {c b : Config}

theorem finish (stage : Prepared d f g q s)
    (typed : Valid d.types g.slots out) (kept : Returns g.formals (arguments q s) out)
    {gs : List Loan} (perm : q.loans.Perm gs) (v : Value) :
    Mixed.finish {q with loans := gs} (erase q.loans (Mixed.caller s q)) out v =
    Mixed.finish {q with loans := gs} (Mixed.caller s q) out v := by
  obtain ⟨_,_,_,snap⟩ := Mixed.prepared stage.bound.bindings.1
  have ready := (stage.bound.replies typed (kept.reindex stage.modes)).1
  have seen := pending snap ready
  have eq : restore out gs (erase q.loans (Mixed.caller s q)) =
      restore out gs (Mixed.caller s q) := by
    rw [permute perm,restore_same (seen.reorder perm)]
  simp only [Mixed.finish,eq]

theorem action (h : Effect d r l m u) (ok : Allowed o) :
    perform d r o (shadow m) l = (act d r o m l).map shadow := by
  cases h with
  | silent => rfl
  | push chosen _ _ _ stage =>
    subst_vars
    simp [perform,shadow,act,held,stage]
  | @pop e i s q f g stack a out t chosen _ _ stage kept _ conclusion _ _ _ =>
    obtain ⟨_,actual,final,_,_,execute,_⟩ := conclusion
    have replay := execute _ (Nat.lt_succ_self _) o.inner ok.1
    have restore := finish stage final.typed (kept.trans final.returns) (ok.2 q.loans) .unit
    simp [perform,shadow,held,act,guard,replay,restore,Option.map_eq_bind]
    rw [Option.bind_assoc]
    rfl

theorem edge (h : Edge p d r c l b) (ok : Allowed o) :
    next p d r o (physical c) = some (l,physical b) := by
  have previous := h.orders o ok
  simp only [step,h.scalar,bind,Option.bind_some] at previous
  obtain ⟨a,ran,last⟩ := Option.bind_eq_some_iff.mp previous
  have eq : a = b.memory := by
    have same : some (l,Config.mk b.scalar a) = some (l,b) := last
    exact congrArg Config.memory (Prod.mk.inj (Option.some.inj same)).2
  subst a
  simp [next,physical,h.scalar,action h.memory ok,ran]

end Makoto.S1.Loans.Nested.Borrow.Joint.Vacancy
