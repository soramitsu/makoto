import HostHeapLocal

/-! The continuations do not receive streams. The execution judgment
    fixes the decisions already consumed by a prefix and permits every
    continuation of that prefix. -/
namespace Makoto.S1.HostReserve.VC
open Schema Raw.Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {C : Type} {obs : Obs} {p : Schema.Program} {f : Func} {k : StmtKind}
  {b : Raw.Budget} {n : Nat} {cur : Raw.Cursor C} {c : Raw.Config C}

abbrev Goal (C : Type) := Raw.Config C → State → Raw.Full.Value → Prop
abbrev Continue (C : Type) := Raw.Config C → State → Prop
abbrev Run (C : Type) (obs : Obs) :=
  Outcome C (HostBox.Memory obs) Raw.Full.Value Raw.Full.Fault

def accept (limit : Bool) (Q : Goal C) : Run C obs → Prop
  | .success out => Q out.state (snapshot out.memory) out.value
  | .rejected why .. => why = .limit ∧ limit = true

def follow (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget)
    (limit : Bool) (Q : Goal C) (later : Continue C) (c : Raw.Config C) : X Change → Prop
  | .error why => why = .limit ∧ limit = true
  | .ok d =>
    let e := Raw.step cur p b d.advice c
    Calls.shape p d.data.calls = true ∧
      match e.status,d.result with
      | .running,none => later e.state d.data
      | .returned,some v => Calls.finish p d.data.calls v = true ∧ Q e.state d.data v
      | _,_ => False

def step (cur : Raw.Cursor C) (p : Schema.Program) (f : Func) (obs : Obs) (b : Raw.Budget)
    (limit : Bool) (Q : Goal C) (later : Continue C) : Continue C :=
  fun c s => if spent cur b c then limit = true else
    ∀ bit, ∀ x : Machine.Choice obs,
      follow cur p b limit Q later c (select (operation cur p f s c.live.stack) bit x)

def generate (cur : Raw.Cursor C) (p : Schema.Program) (f : Func) (obs : Obs)
    (b : Raw.Budget) (limit : Bool) (Q : Goal C) : Nat → Continue C
  | 0 => fun _ _ => limit = true
  | n+1 => step cur p f obs b limit Q (generate cur p f obs b limit Q n)

def agree (o u : Oracle) (n : Nat) := ∀ i, i < n → u i = o i

def fixed (cur : Raw.Cursor C) (p : Schema.Program) (f : Func) (b : Raw.Budget)
    (limit : Bool) (Q : Goal C) (n : Nat) (o : Oracle) (rs : Machine.Tape obs) : Continue C :=
  fun c s => accept limit Q (drive cur (engine obs o) p f b n c (attach s rs))

def all (cur : Raw.Cursor C) (p : Schema.Program) (f : Func) (obs : Obs)
    (b : Raw.Budget) (limit : Bool) (Q : Goal C) (n : Nat) (prev : Oracle) : Continue C :=
  fun c s => ∀ u, agree prev u s.next → ∀ rs : Machine.Tape obs, fixed cur p f b limit Q n u rs c s

variable {s : State} {o u : Oracle} {rs : Machine.Tape obs} {d : X Change}
  {Q : Goal C} {limit : Bool}

private theorem before (d : HostBox.Change obs) (r : Run C obs) :
    accept limit Q (r.before d) ↔ accept limit Q r := by cases r <;> rfl

theorem single {tail : Machine.Tape obs}
    (room : spent cur b c = false)
    (ran : operation cur p f s c.live.stack o rs = fill tail d) :
    fixed cur p f b limit Q (n+1) o rs c s ↔
      follow cur p b limit Q (fixed cur p f b limit Q n o tail) c d := by
  unfold operation at ran
  rw [fixed,drive]
  simp only [room,Bool.false_eq_true,ite_false,ran]
  cases d with
  | error => rfl
  | ok v =>
    have typed : (engine obs o).shape p f (attach v.data tail) = Calls.shape p v.data.calls := rfl
    cases shape : Calls.shape p v.data.calls with
    | false =>
      simp only [fill,typed,shape,Bool.false_eq_true,ite_false,follow,false_and]
      simp [accept,engine,HostBox.engine]
    | true =>
      simp only [fill,typed,shape,ite_true,follow,true_and]
      cases st : (Raw.step cur p b v.advice c).status <;> cases ret : v.result <;>
        simp [engine,HostBox.engine,Machine.engine,accept,fixed,attach,snapshot]
      all_goals try exact before _ _
      rename_i val
      cases final : Calls.finish p v.data.calls val <;> simp

theorem combine {prev : Oracle} :
    (∀ u, agree prev u (nextAt s d) → ∀ rs : Machine.Tape obs,
        follow cur p b limit Q (fixed cur p f b limit Q n u rs) c d) ↔
      follow cur p b limit Q (all cur p f obs b limit Q n prev) c d := by
  obtain ⟨rs⟩ := Machine.possible obs
  cases d with
  | error =>
    exact ⟨fun h => h prev (fun _ _ => rfl) rs,fun h _ _ _ => h⟩
  | ok v =>
    simp only [follow,nextAt]
    have same : agree prev prev v.data.next := fun _ _ => rfl
    cases st : (Raw.step cur p b v.advice c).status <;> cases ret : v.result <;>
      first | exact ⟨fun h => h prev same rs,fun h _ _ _ => h⟩
            | exact ⟨fun h => ⟨(h prev same rs).1,fun u eq rs => (h u eq rs).2⟩,
                fun h u eq rs => ⟨h.1,h.2 u eq rs⟩⟩

end Makoto.S1.HostReserve.VC
