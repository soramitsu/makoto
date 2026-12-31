import HostPayloadAction

/-! Track published references at each reachable state. For an
    entry return, record the result in place of the returning frame
    and keep all outstanding workers and cells in the inventory.
    This record is an observation of the exit, not a scheduler step. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Schedule.Payload
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

variable {Q V F : Type} {view : View Q V} {s t : State}
    {a b : Tasks.Pool Q V} {i j tag root : Nat}
    {q : Q} {m : Tasks.Machine Q V F} {spec : Tasks.Spec Q V}

variable {keep : State → Prop} [DecidableEq V] {read : Tasks.Cell V → List Nat}
    {v : V} {out : Tasks.State Q V F}

def Policy (keep : State → Prop) (view : View Q V) (read : Tasks.Cell V → List Nat)
    (m : Tasks.Machine Q V F) (root : Nat) (q : Q) :=
  ∀ a, Tasks.Reachable m (Tasks.initial root q) (.running a) →
    ∀ s, keep s → Holds view read s a → ∀ i tag w, a.tasks.read i = some (.live tag w) →
      Local keep view read m a s w (m.dispatch w)

def record (a : Tasks.Pool Q V) (root : Nat) (v : V) : Tasks.Pool Q V :=
  {a with tasks := a.tasks.put Tasks.mainId (some (.done root v))}

def Tracked (keep : State → Prop) (view : View Q V) (read : Tasks.Cell V → List Nat) (s : State) (a : Tasks.Pool Q V) :=
  ∃ t, keep t ∧ Holds view read t a ∧ t.books.Perm s.books

def Post (keep : State → Prop) (view : View Q V) (read : Tasks.Cell V → List Nat) (s : State)
    (m : Tasks.Machine Q V F) (root : Nat) (q : Q) : Tasks.State Q V F → Prop
  | .fault _ => False
  | .running a => Tracked keep view read s a
  | .exit v => ∃ a, Tasks.Reachable m (Tasks.initial root q) (.running a) ∧
      Tasks.Step m (.running a) (.exit v) ∧ Tracked keep view read s (record a root v)

theorem returned (valid : a.Valid spec root)
    (hit : a.tasks.read i = some (.live tag q))
    (ok : Local keep view read m a s q (m.dispatch q))
    (step : Tasks.Fire m a i tag (m.dispatch q) (.exit v)) :
    Moved keep view read s a (record a root v) := by
  have value := valid.tasks.2 _ _ hit
  generalize m.dispatch q = act at ok step
  cases step with
  | exit who =>
    have tagEq := value.2.1 who
    subst tag
    subst i
    obtain ⟨t,holds,pay⟩ := ok
    exact ⟨t,_,_,holds,pay,change hit value.1.2 _⟩

omit [DecidableEq V] in
theorem tracked (prior : Holds view read t a) (names : t.books.Perm s.books)
    (action : Moved keep view read t a b) : Tracked keep view read s b := by
  obtain ⟨u,_,_,holds,bal,step⟩ := action
  obtain ⟨now,kept⟩ := step.keep prior bal
  exact ⟨u,holds,now,kept.trans names⟩

def start (root : Nat) (q : Q) : Tasks.Pool Q V :=
  ⟨Tasks.Table.empty.push (.live root q),Tasks.Table.empty⟩

theorem correct (goals : Tasks.AllGoals m spec) (init : spec.frame root q)
    (beginning : keep s) (first : Holds view read s (start root q)) (policy : Policy keep view read m root q)
    (path : Tasks.Reachable m (Tasks.initial root q) out) :
    out.valid spec root ∧ Post keep view read s m root q out := by
  have safety := Tasks.sound goals init
  refine ⟨safety _ path,?_⟩
  induction path with
  | refl => exact ⟨s,beginning,first,.refl _⟩
  | @step before after prior step ih =>
    have valid := safety _ prior
    have legal := safety _ (.step prior step)
    cases step with
    | @schedule pool i tag w _ hit fire =>
      obtain ⟨t,holds,held,names⟩ := ih
      have ok := policy pool prior t holds held i tag w hit
      cases after with
      | fault => exact legal
      | running => exact tracked held names (moved valid hit ok fire)
      | exit => exact ⟨pool,prior,.schedule hit fire,tracked held names (returned valid hit ok fire)⟩

#print axioms returned
#print axioms tracked
#print axioms correct
end Makoto.S1.Raw.Full.SharedHeap.Schedule.Payload
