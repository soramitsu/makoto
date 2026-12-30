import HostFlowDynamicTotal

/-! Recover local duties from generated conditions. The witness for a
    terminating function uses the unspent proof fuel plus the elapsed
    statement ticks. Only the local clock bound appears in the duties. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic
open Schema Raw Full Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {root : Origin}
    {slots : List Nat} {c : Raw.Config Window} {m : Calls.State}
    {obs : Machine.Obs} {w : Effects.World} {n bound : Nat} {limit : Bool}
    {Q : Machine.Goal Window} {I J : Continue Window}

theorem tick {C : Type} (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget)
    (a : Advice) (u : Raw.Config C) :
    (Raw.step cur p b a u).state.ticks ≤ u.ticks + 1 := by
  dsimp only [Raw.step]
  cases top : u.live.stack with
  | nil => exact Nat.le_succ _
  | cons h rest =>
    cases h with
    | loop l phase =>
      cases phase <;> simp only [Raw.dispatch,Raw.phaseStep] <;>
        (repeat' split) <;> first | exact Nat.le_succ _ | exact Nat.le_refl _
    | block x =>
      rw [Raw.dispatch]
      cases cur.fetch x with
      | none => exact Nat.le_succ _
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        rw [Raw.fetch]
        split
        · exact Nat.le_succ _
        dsimp only
        split
        · exact Nat.le_refl _
        exact Nat.le_of_eq (Raw.actionCost _ _ _ _).2

theorem ordinary {act : X Calls.Change}
    (cont : ∀ (z : Raw.Config Window) r v, z.ticks ≤ c.ticks + 1 → J z r v → I z r v)
    (ok : follow machine p b limit Q J c w act) (rs : Machine.Tape obs) :
    localGoal p b Q I c (Machine.ordinary ⟨m,w,rs⟩ act) := by
  cases act with
  | error why => exact fun named => named.2.2 ok.1
  | ok d =>
    simp only [follow] at ok
    simp only [Machine.ordinary,localGoal]
    cases ret : d.result <;> cases next : (Raw.step machine p b d.advice c).status <;>
      simp only [next,ret] at ok
    all_goals first | exact ok.2.elim | exact ok.2.2 | exact cont _ _ _ (tick _ _ _ _ _) ok.2

/-- Every current tape element supplies the post-state used by the
    generated condition. Later replies remain universally quantified. -/
theorem localStep (free : Full.spent machine b c = false)
    (cont : ∀ (z : Raw.Config Window) r v, z.ticks ≤ c.ticks + 1 → J z r v → I z r v)
    (ok : Machine.VC.step machine p f obs b limit Q J c m w) (rs : Machine.Tape obs) :
    localGoal p b Q I c
      (Full.effectAt machine (Machine.engine obs) p f ⟨m,w,rs⟩ c.live.stack) := by
  simp only [Machine.VC.step,free,Bool.false_eq_true,if_false] at ok
  cases site : markedAt machine p c.live.stack with
  | none =>
    rw [site] at ok
    rw [Machine.unchanged _ (unmarked site)]
    exact ordinary cont ok rs
  | some k =>
    simp only [site] at ok
    cases read : Machine.check p m k with
    | none =>
      simp only [read] at ok
    | some pair =>
      obtain ⟨g,a⟩ := pair
      simp only [read] at ok
      obtain ⟨out,u,done⟩ := Machine.admitted read rs w
      have post := (exactStep (Machine.checked read).2.1).mp ⟨_,done⟩
      rw [(markedHere site).2,Machine.host read done]
      exact ordinary (m := m) cont (ok out u post) (Machine.tail rs)

theorem partialDuties (inv : invariant machine p f obs b Q I) :
    Duties slots root p f obs b true 0 Q I :=
  ⟨by simp,fun _ _ _ _ here free => localStep free (fun _ _ _ _ h => h) (inv _ _ _ here)⟩

def clock (p : Schema.Program) (f : Func) (obs : Machine.Obs) (b : Raw.Budget)
    (Q : Machine.Goal Window) (bound : Nat) : Continue Window :=
  fun z r v => ∃ n, z.ticks + n ≤ bound ∧ generate machine p f obs b false Q n z r v

theorem totalDuties :
    Duties slots root p f obs b false bound Q (clock p f obs b Q bound) := by
  constructor
  · rintro _ z r v _ ⟨n,cap,ok⟩
    cases n with
    | zero => exact (zeroFuel ok).elim
    | succ n => omega
  rintro z r v _ ⟨n,cap,ok⟩ free
  cases n with
  | zero => exact (zeroFuel ok).elim
  | succ n =>
    rw [generate] at ok
    exact localStep free (fun _ _ _ time later => ⟨n,by omega,later⟩) ok

#print axioms tick
#print axioms ordinary
#print axioms localStep
#print axioms partialDuties
#print axioms totalDuties
end Makoto.S1.HostLive.StaticFlow.Dynamic
