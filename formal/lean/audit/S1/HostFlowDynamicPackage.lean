import HostFlowDynamicDuties

/-! For complete checked host selections, local safety and clock
    obligations are equivalent to the execution contract. The old
    structural depth scan is sufficient but no longer required. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic
open Schema Raw Full Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {slots : List Nat} {spec : Specification}
    {i : Nat} {f : Func} {code : Block} {args : List Full.Value}
    {obs : Machine.Obs} {input : Calls.Oracle} {w : Effects.World}
    {b : Raw.Budget} {bound n : Nat} {post : Contract}

/-- The bound may depend on the actual arguments, world and observations.
    All larger step and stack budgets and every admitted host reply tape
    must obey the same bound. -/
def Goals (slots : List Nat) (p : Schema.Program) (spec : Specification) : Prop :=
  ∀ i ∈ slots, ∀ f code, p.fns[i]? = some f → f.body = some code →
    ∀ args, spec.legal p f args → ∀ input obs w,
      (∀ b : Raw.Budget, 0 < b.depth →
        Checks slots p i f code args input obs w b true 0 (spec.ensures args w)) ∧
      (f.mayDiverge = false → ∃ time, ∀ b : Raw.Budget, time < b.depth → time ≤ b.steps →
        Checks slots p i f code args input obs w b false time (spec.ensures args w))

def Typed (slots : List Nat) (p : Schema.Program) (spec : Specification) : Prop :=
  ∀ i ∈ slots, ∀ f code, p.fns[i]? = some f → f.body = some code →
    ∀ args, spec.legal p f args → Static.Admissible p f args

theorem condition (checked : selection p slots = true) (inside : i ∈ slots)
    (idx : p.fns[i]? = some f) (body : f.body = some code)
    (typed : Static.Admissible p f args)
    (localOK : Checks slots p i f code args input obs w b false bound post)
    (depth : bound < b.depth) (steps : bound ≤ b.steps) (fuel : 10 * bound + 4 ≤ n) :
    conditions p i args input obs w b n false post := by
  obtain ⟨g,slot,good⟩ := member checked inside
  rw [idx] at slot
  cases slot
  have positive : 0 < b.depth := by omega
  obtain ⟨s,x,eq,beginning⟩ := begun good idx typed positive
  rw [body] at eq
  cases eq
  have prep := beginning.2.2.2.2
  have inv := entered good beginning input
  obtain ⟨I,init,duties⟩ := localOK
  refine ⟨positive,?_⟩
  simp only [Machine.VC.initial,idx,beginning.2.2.1,prep,Option.bind_eq_bind,
    Option.bind_some,Option.pure_def]
  apply total checked duties inv (init s prep) (Nat.le_refl _) steps depth
  simp [Raw.charge,Raw.bill,Raw.cost,Raw.start]
  omega

theorem sound (ok : selection p slots = true) (typed : Typed slots p spec)
    (goals : Goals slots p spec) : Selected slots p spec := by
  intro i inside f code idx body args legal input obs w
  have admissible := typed i inside f code idx body args legal
  obtain ⟨safe,done⟩ := goals i inside f code idx body args legal input obs w
  constructor
  · intro b depth n
    exact functionIff.mp
      (StaticFlow.condition ok inside idx body admissible depth (safe b depth) (by simp))
  intro must
  obtain ⟨time,checks⟩ := done must
  refine ⟨time+1,time,10*time+4,by omega,?_⟩
  intro b room steps n enough
  exact functionIff.mp (condition ok inside idx body admissible (checks b room steps) room steps enough)

/-- A uniform execution-fuel threshold supplies a clock bound. The
    extracted invariant counts the ticks already spent and the fuel
    still available, without storing the future reply tape. -/
theorem complete (holds : Selected slots p spec) : Goals slots p spec := by
  intro i inside f code idx body args legal input obs w
  obtain ⟨safe,done⟩ := holds i inside f code idx body args legal input obs w
  have entry : Raw.beginAt machine p i = some ⟨Raw.start machine i code,[],0⟩ := by
    simp [Raw.beginAt,idx,body]
  obtain ⟨s,prep⟩ : ∃ s, Calls.prepare p f args = some s := by
    cases prep : Calls.prepare p f args with
    | some s => exact ⟨s,rfl⟩
    | none =>
      have stuck := (functionIff.mpr (safe ⟨0,1⟩ (by decide) 0)).2
      simp [Machine.VC.initial,idx,entry,prep] at stuck
  constructor
  · intro b depth
    obtain ⟨I,init,step⟩ := (allFuel idx entry prep depth).mp
      (fun n => functionIff.mpr (safe b depth n))
    refine ⟨I,?_,partialDuties step⟩
    intro r ok
    cases Option.some.inj (ok.symm.trans prep)
    exact init
  intro must
  obtain ⟨depth,steps,fuel,_,execution⟩ := done must
  let time := max fuel (max depth steps)
  refine ⟨time,?_⟩
  intro b high many
  have generated := (functionIff.mpr
    (execution b (by unfold time at high; omega) (by unfold time at many; omega)
      fuel (Nat.le_refl _))).2
  simp only [Machine.VC.initial,idx,entry,prep,Option.bind_eq_bind,Option.bind_some,Option.pure_def] at generated
  refine ⟨clock p f obs b (spec.ensures args w p f) time,?_,totalDuties⟩
  intro r ok
  cases Option.some.inj (ok.symm.trans prep)
  exact ⟨fuel,by simp [time]; omega,generated⟩

theorem selectionIff (ok : selection p slots = true) (typed : Typed slots p spec) :
    Goals slots p spec ↔ Selected slots p spec := ⟨sound ok typed,complete⟩

theorem packageIff {bs : List UInt8} (read : decodeAll bs = some p)
    (ok : selection p slots = true)
    (covers : ∀ i f code, p.fns[i]? = some f → f.body = some code → i ∈ slots)
    (typed : Typed slots p spec) :
    (∀ q, Represents bs q ↔ q = p) ∧ (Goals slots p spec ↔ whole satisfies p spec) := by
  refine ⟨uniqueAt read,?_⟩
  rw [selectionIff ok typed]
  exact ⟨fun h i f code idx body => h i (covers i f code idx body) f code idx body,
    fun h i _ f code idx body => h i f code idx body⟩

#print axioms condition
#print axioms sound
#print axioms complete
#print axioms selectionIff
#print axioms packageIff
end Makoto.S1.HostLive.StaticFlow.Dynamic
