import HostFlowDuties

/-! Contract conditions for a checked selection. These hypotheses are
    local to entries and individual transitions. Coverage is a separate
    requirement for the package theorem. -/
namespace Makoto.S1.HostLive.StaticFlow
open Schema Raw Full Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {slots : List Nat} {spec : Specification}
  {i : Nat} {f : Func} {code : Block} {args : List Full.Value}
  {obs : Machine.Obs} {input : Calls.Oracle} {w : Effects.World}
  {b : Raw.Budget} {limit : Bool} {bound n : Nat} {post : Contract}

def Checks (slots : List Nat) (p : Schema.Program) (i : Nat) (f : Func) (code : Block)
    (args : List Full.Value) (input : Calls.Oracle) (obs : Machine.Obs) (w : Effects.World)
    (b : Raw.Budget) (limit : Bool) (bound : Nat) (post : Contract) : Prop :=
  ∃ I, (∀ s, Calls.prepare p f args = some s →
      I ⟨Raw.start machine i code,[],0⟩ (Calls.boot f i s b input) w) ∧
    Duties slots ⟨f,args⟩ p f obs b limit bound (post p f) I

theorem condition (checked : selection p slots = true) (inside : i ∈ slots)
    (idx : p.fns[i]? = some f) (body : f.body = some code)
    (typed : Static.Admissible p f args) (depth : 0 < b.depth)
    (localOK : Checks slots p i f code args input obs w b limit bound post)
    (budget : limit = false →
      (∃ fuel, Ceiling.scan p fuel (b.depth-1) code = true) ∧ bound ≤ b.steps ∧ 10*bound+4 ≤ n) :
    conditions p i args input obs w b n limit post := by
  obtain ⟨g,slot,good⟩ := member checked inside
  rw [idx] at slot
  cases slot
  obtain ⟨s,x,eq,beginning⟩ := begun good idx typed depth
  rw [body] at eq
  cases eq
  have prep := beginning.2.2.2.2
  have inv := entered good beginning input
  obtain ⟨I,init,duties⟩ := localOK
  refine ⟨depth,?_⟩
  simp only [Machine.VC.initial,idx,beginning.2.2.1,prep,Option.bind_eq_bind,
    Option.bind_some,Option.pure_def]
  apply discharge checked duties inv (init s prep)
  intro total
  obtain ⟨⟨_,scan⟩,steps,enough⟩ := budget total
  refine ⟨Ceiling.initial depth idx body scan beginning.2.2.1,steps,?_⟩
  simp [Raw.charge,Raw.bill,Raw.cost,Raw.start]
  omega

def Obligations (slots : List Nat) (p : Schema.Program) (spec : Specification) : Prop :=
  ∀ i ∈ slots, ∀ f code, p.fns[i]? = some f → f.body = some code →
    ∀ args, spec.legal p f args → Static.Admissible p f args ∧ ∀ input obs w,
      (∀ b : Raw.Budget, 0 < b.depth →
        Checks slots p i f code args input obs w b true 0 (spec.ensures args w)) ∧
      (f.mayDiverge = false → ∃ extra fuel time, Ceiling.scan p fuel extra code = true ∧
        ∀ b : Raw.Budget, extra < b.depth → time ≤ b.steps →
          Checks slots p i f code args input obs w b false time (spec.ensures args w))

def Selected (slots : List Nat) (p : Schema.Program) (spec : Specification) : Prop :=
  ∀ i ∈ slots, ∀ f code, p.fns[i]? = some f → f.body = some code →
    ∀ args, spec.legal p f args → ∀ input obs w,
      (∀ b : Raw.Budget, 0 < b.depth → ∀ n,
        satisfies p i args input obs w b n true (spec.ensures args w)) ∧
      (f.mayDiverge = false → ∃ depth steps fuel, 0 < depth ∧
        ∀ b : Raw.Budget, depth ≤ b.depth → steps ≤ b.steps → ∀ n, fuel ≤ n →
          satisfies p i args input obs w b n false (spec.ensures args w))

theorem selectionSound (ok : selection p slots = true) (proof : Obligations slots p spec) :
    Selected slots p spec := by
  intro i inside f code idx body args legal input obs w
  obtain ⟨typed,each⟩ := proof i inside f code idx body args legal
  obtain ⟨safe,total⟩ := each input obs w
  constructor
  · intro b depth n
    exact functionIff.mp (condition ok inside idx body typed depth (safe b depth) (by simp))
  · intro must
    obtain ⟨extra,fuel,time,scan,checks⟩ := total must
    refine ⟨extra+1,time,10*time+4,by omega,?_⟩
    intro b room steps n enough
    exact functionIff.mp (condition ok inside idx body typed (by omega) (checks b room steps)
      (fun _ => ⟨⟨fuel,larger (by omega) scan⟩,steps,enough⟩))

theorem packageSound {bs : List UInt8} (read : decodeAll bs = some p)
    (ok : selection p slots = true)
    (covers : ∀ i f code, p.fns[i]? = some f → f.body = some code → i ∈ slots)
    (proof : Obligations slots p spec) :
    (∀ q, Represents bs q ↔ q = p) ∧ whole satisfies p spec :=
  ⟨uniqueAt read,fun i f code idx body => selectionSound ok proof i (covers i f code idx body)
    f code idx body⟩

#print axioms condition
#print axioms selectionSound
#print axioms packageSound
end Makoto.S1.HostLive.StaticFlow
