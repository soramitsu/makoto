import HostTypedMixed

/-! Quantifiers for decoded programs. Every allocation cursor, read stream,
    heap policy and completed host tape is included. Total functions obtain
    thresholds independent of the initial world, observations and replies. -/
namespace Makoto.S1.Cooperative.Network.Typed.Mixed
open Schema Raw.Full Raw.Full.Goal HostLive
open HostLive.StaticFlow.CellStep Constructor Constructor.Entry
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC (actual)
open HostReserve.VC.Bound (threshold)

set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

abbrev Law := HostReserve.VC.Input → Func → (obs : Machine.Obs) →
  HostBox.Oracle → Machine.Tape obs → Bool → Prop

def Across [Meaning] (p : Schema.Program) (law : Law) : Prop :=
  ∀ next i (f : Func) (code : Raw.Block), p.fns[i]? = some f → f.body = some code →
    ∀ args, Static.Admissible p f args → Requires p f args → ∀ input,
      (∀ (b : Raw.Budget) obs w fuel oracle tape,
        law ⟨i,args,b,fuel,next,w,input⟩ f obs oracle tape true) ∧
      (f.mayDiverge = false → ∃ depth steps, ∀ b : Raw.Budget,
        depth ≤ b.depth → steps ≤ b.steps → ∀ obs w fuel, threshold b ≤ fuel →
        ∀ oracle tape, law ⟨i,args,b,fuel,next,w,input⟩ f obs oracle tape false)

def Checked [Meaning] (R : Property) (bs : List UInt8) (p : Schema.Program)
    (drivers : Coverage.Drivers) : Prop :=
  Across p fun a f obs oracle tape allow =>
    Decision R bs p (actual a oracle tape) f (drivers obs a) allow

def Certified (R : Property) (bs : List UInt8) (p : Schema.Program)
    (drivers : Coverage.Drivers) : Prop :=
  Coverage.Transcript.Certified bs p drivers ∧
    ∀ m, Goal.Follows p m → @Checked m R bs p drivers

variable {bs : List UInt8} {p : Schema.Program} {drivers : Coverage.Drivers} {R : Property}

theorem table [Meaning] (runs : Realizes R) (dec : Raw.decodeAll bs = some p)
    (ok : ∀ next, Coverage.Correct bs p next drivers) : Checked R bs p drivers := by
  intro next i f code idx body args good pre input
  obtain ⟨safe,total⟩ := ok next i f code idx body args good pre input
  constructor
  · intro b obs w fuel o rs
    by_cases depth : b.depth = 0
    · exact .inr (.inr ⟨rfl,zero dec depth⟩)
    obtain ⟨_,_,_,every⟩ := safe b (Nat.pos_of_ne_zero depth) obs w fuel
    exact Mixed.decide runs (Raw.uniqueAt dec) (every o rs)
  intro must
  obtain ⟨d,s,finish⟩ := total must
  refine ⟨d+1,s,?_⟩
  intro b deep long obs w fuel room o rs
  obtain ⟨_,_,_,every⟩ := finish b (by omega) (by omega) long obs w fuel room
  exact Mixed.decide runs (Raw.uniqueAt dec) (every o rs)

theorem certified (runs : Realizes R) (dec : Raw.decodeAll bs = some p)
    (ok : Coverage.Transcript.Certified bs p drivers) : Certified R bs p drivers := by
  refine ⟨ok,?_⟩
  intro m eqs
  letI : Meaning := m
  exact table runs dec (ok.2.2 m eqs).2

theorem obligations (runs : Realizes R) (dec : Raw.decodeAll bs = some p)
    (goals : Coverage.Transcript.Obligations p drivers) : Certified R bs p drivers :=
  certified runs dec (Coverage.Transcript.correct dec goals)

def inputOf {obs : Machine.Obs} (a : HostBox.Request obs) : HostReserve.VC.Input :=
  ⟨a.fid,a.args,a.budget,a.fuel,a.next,a.world,a.input⟩

theorem Certified.request {obs : Machine.Obs} {a : HostBox.Request obs} {m : Meaning}
    {f : Func} {code : Raw.Block} (ok : Certified R bs p drivers) (eqs : Goal.Follows p m)
    (idx : p.fns[a.fid]? = some f) (body : f.body = some code)
    (good : Static.Admissible p f a.args) (pre : @Requires m p f a.args) :
    @Decision obs m R bs p a f (drivers obs (inputOf a)) true :=
  (ok.2 m eqs a.next a.fid f code idx body a.args good pre a.input).1
    a.budget obs a.world a.fuel a.oracle a.tape

#print axioms table
#print axioms certified
#print axioms obligations
#print axioms Certified.request
end Makoto.S1.Cooperative.Network.Typed.Mixed
