import HostMixedControl

/-! Factor away shallow and exhausted Echo calls. The first two
    interpreter frames leave ordinary resource limits on all those paths,
    independently of the ambient world, cursor, tapes and scheduling choices. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192


namespace Startup
variable {p : Schema.Program} {f g : Func} {t : Store} {obs : Machine.Obs}

variable {i : Nat} {span : Span} {rest : Raw.Block} {a : HostReserve.VC.Input}
    {Q : Rules.Goal} {J : Rules.Continue} {n : Nat}

theorem shallow (h : Shape p f g t) (id : a.fid = 10)
    (depth : a.budget.depth ≤ 1) :
    Rules.generate p f obs a.budget true Q J n (cursor i span rest) (boot a f t) := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [Rules.generate]
    split
    · trivial
    intro bit x
    have clear : (boot a f t).calls.live.views = [] := by
      simp only [boot,Calls.boot,Calls.viewsOf,h.parent]
      rfl
    have room : ¬ 0 < (boot a f t).calls.room := by
      change ¬ 0 < a.budget.depth - 1
      omega
    rw [effect h _ id clear,if_neg room]
    exact ⟨rfl,rfl⟩

theorem short (h : Shape p f g t) (id : a.fid = 10)
    (exhausted : a.budget.depth ≤ 1 ∨ a.budget.steps ≤ 1 ∨ n ≤ 1) :
    Rules.generate p f obs a.budget true Q J n (cursor i span rest) (boot a f t) := by
  by_cases depth : a.budget.depth ≤ 1
  · exact shallow h id depth
  cases n with
  | zero => rfl
  | succ n =>
    by_cases steps : a.budget.steps ≤ 0
    · have stop : spent Raw.machine a.budget (cursor i span rest) = true := by
        change (true && decide (a.budget.steps ≤ 0)) = true
        simp [steps]
      simp only [Rules.generate,stop,ite_true]
    obtain ⟨st,tail,body⟩ := h.target
    apply (advance h body id (Nat.lt_of_not_le steps) (Nat.lt_of_not_le depth)).mpr
    cases n with
    | zero => rfl
    | succ n =>
      have last : a.budget.steps ≤ 1 := by omega
      have stop : spent Raw.machine a.budget (inside i span rest (st :: tail)) = true := by
        change (true && decide (a.budget.steps ≤ 1)) = true
        simp [last]
      simp only [Rules.generate,stop,ite_true]

theorem safe (h : Shape p f g t) (id : a.fid = 10) (args : a.args = [])
    (positive : 0 < a.budget.depth)
    (tiny : a.budget.depth ≤ 1 ∨ a.budget.steps ≤ 1 ∨ a.fuel ≤ 1)
    [Meaning] : Ordinary p a f obs true := by
  obtain ⟨i,span,rest,body⟩ := h.initial
  refine ⟨cursor i span rest,t,⟨positive,id.symm ▸ h.caller,?_,?_⟩,short h id tiny⟩
  · simp [Raw.beginAt,id,h.caller,body,cursor]
  · rw [args,h.ready]

#print axioms shallow
#print axioms short
#print axioms safe

variable {bs : List UInt8} {drivers : Drivers} {M : Meaning}

def Active [Meaning] (p : Schema.Program) (drivers : Drivers) : Prop :=
  ∀ f, p.fns[10]? = some f → ∀ next input (b : Raw.Budget),
    1 < b.depth → 1 < b.steps → ∀ obs w fuel, 1 < fuel →
    let a : HostReserve.VC.Input := ⟨10,[],b,fuel,next,w,input⟩
    Check p a f (drivers obs a) true

theorem focus (ready : check p = true) :
    @Parent M p drivers ↔ @Active M p drivers := by
  constructor
  · intro all f slot next input b depth _ obs w fuel _
    exact all f slot next input b (by omega) obs w fuel
  · intro active f slot next input b pos obs w fuel
    by_cases small : b.depth ≤ 1 ∨ b.steps ≤ 1 ∨ fuel ≤ 1
    · obtain ⟨g,t,h⟩ := inspected ready slot
      letI : Meaning := M
      exact Or.inl (safe h rfl rfl pos small)
    · exact active f slot next input b (by omega) (by omega) obs w fuel (by omega)

theorem residual (ok : echo bs = some p) (ready : check p = true) :
    Obligations p drivers ↔ @Active M p drivers := (pending ok).trans (focus ready)

theorem discharge (ok : echo bs = some p) (ready : check p = true)
    (active : @Active M p drivers) : Certified bs p drivers :=
  correct (checked ok).1 ((residual ok ready).mpr active)

#print axioms focus
#print axioms residual
#print axioms discharge
end Startup
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
