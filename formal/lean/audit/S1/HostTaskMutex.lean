import HostTaskOwners

/-! The selected cell supplies the callback argument at the instant of
    dispatch. A fault ends execution without writing back the cell.
    Owners external to the payload can stay in any order in the saved
    continuation. The payload itself must have no separately tracked
    references in this projection. -/
namespace Makoto.S1.HostReserve.VC.Scheduled.Mutex
open Raw.Full.SharedHeap Raw.Full.SharedHeap.Schedule HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {A Q V F : Type} {obs : Obs} {j tag i t : Nat} {p : Schema.Program}

theorem preserve [DecidableEq V] {view : Raw.Full.SharedHeap.Schedule.View Q V}
    {m : Tasks.Machine Q V F} {a : Tasks.Pool Q V} {s : Raw.Full.SharedHeap.State}
    {q : Q} {call : Tasks.Lock Q V F} (good : Good s)
    (keep : ∀ old o next x, a.cells.read j = some ⟨.mutex,t,old⟩ →
      call.body old o (.ok (next,x)) → (view.stack (call.resume x)).Perm (view.stack q)) :
    localGoals view m a s i q (.withLock j t call) :=
  fun old o next x found ran => ⟨s,(Balance.refl good _).reorder (.refl _) (keep old o next x found ran)⟩

abbrev Callback (A : Type) := A → Tasks.Oracle → Except Raw.Full.Fault (A × A)

def Total (I : A → Prop) (op : Callback A) : Prop :=
  ∀ old, I old → ∀ o, ∃ next x, op old o = .ok (next,x) ∧ I next

inductive Payload (A : Type) (obs : Obs) where
  | offer (bit : Bool) (reply : Machine.Choice obs)
  | value (v : A)
  | worker
  | completed

def applyTo (op : Callback A) (v : Payload A obs) (o : Tasks.Oracle) :
    Except Raw.Full.Fault (Payload A obs × Payload A obs) :=
  match v with
  | .value old =>
    match op old o with
    | .error why => .error why
    | .ok (next,x) => .ok (.value next,.value x)
  | _ => .error .invalid

def lock (op : Callback A) (k : Q) : Tasks.Lock Q (Payload A obs) Raw.Full.Fault where
  body v o out := applyTo op v o = out
  requires v := ∃ a, v = .value a
  ensures old next x := ∃ o, applyTo op old o = .ok (next,x)
  resume _ := k

def committed (r : Tasks.Pool (Frame Q) (Payload A obs)) (i tag j : Nat) (k : Q) :
    Except Raw.Full.Fault (A × A) → Tasks.State (Frame Q) (Payload A obs) Raw.Full.Fault
  | .error why => .fault why
  | .ok (next,_) => .running ((r.resume i tag (.task k)).replaceCell j (some ⟨.mutex,2,.value next⟩))

variable {r : Tasks.Pool (Frame Q) (Payload A obs)}
  {D : Driver Q (Payload A obs) obs} {op : Callback A} {q k : Q} {old : A}
  {out : Tasks.State (Frame Q) (Payload A obs) Raw.Full.Fault}

/-- This equation needs no callback totality assumption and covers
    every success and fault under the actual suspended dispatcher. -/
theorem fire [DecidableEq (Payload A obs)]
    (issue : D.issue q = .schedule (.withLock j 2 (lock op k)))
    (found : r.cells.read j = some ⟨.mutex,2,.value old⟩) :
    Tasks.Fire (machine p D) r i tag ((machine p D).dispatch (.task q)) out ↔
      ∃ o, out = committed r i tag j k (op old o) := by
  change Tasks.Fire _ _ _ _ (dispatch p D (.task q)) _ ↔ _
  rw [dispatch,issue]
  simp only [suspend]
  constructor
  · intro ran
    cases ran with
    | @withLock _ _ _ _ o next x atCell body =>
      rw [found] at atCell
      cases atCell
      change applyTo op (.value old) o = .ok (next,x) at body
      refine ⟨o,?_⟩
      cases run : op old o with
      | error => simp [applyTo,run] at body
      | ok pair =>
        obtain ⟨v,w⟩ := pair
        simp only [applyTo,run] at body
        obtain ⟨rfl,rfl⟩ := body
        rfl
    | @lockFault _ _ _ _ o why atCell body =>
      rw [found] at atCell
      cases atCell
      change applyTo op (.value old) o = .error why at body
      refine ⟨o,?_⟩
      cases run : op old o <;> simp [applyTo,run] at body
      cases body
      rfl
  · rintro ⟨o,rfl⟩
    cases run : op old o with
    | error why =>
      apply Tasks.Fire.lockFault (oracle := o) found
      change applyTo op (.value old) o = .error why
      simp [applyTo,run]
    | ok pair =>
      obtain ⟨next,x⟩ := pair
      apply Tasks.Fire.withLock (oracle := o) (result := .value x) found
      change applyTo op (.value old) o = .ok (.value next,.value x)
      simp [applyTo,run]

#print axioms preserve
#print axioms fire
end Makoto.S1.HostReserve.VC.Scheduled.Mutex
