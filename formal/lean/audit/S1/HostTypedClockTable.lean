import HostTypedClockPackage

/-! The declaration and body judgments share one interpretation.
    Every task slot may diverge. A total function must deliver its
    own result for every tape and allocator above the same thresholds.
    No dispatcher handoff can discharge that obligation. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock.Package
open Schema Raw.Full Raw.Full.Goal HostLive
open HostLive.StaticFlow.CellStep Constructor Constructor.Entry
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {ids : List Nat}
    {obs : Machine.Obs} {f : Func} {code : Raw.Block} {a : HostBox.Request obs}
    {d : Driver obs} {drivers : Coverage.Drivers} {fid : Nat}


open HostReserve.VC (actual)
open HostReserve.VC.Bound (threshold)

def Table [Meaning] (bs : List UInt8) (p : Schema.Program) (ids : List Nat)
    (drivers : Coverage.Drivers) : Prop :=
  ∀ next i (f : Func) (code : Raw.Block), p.fns[i]? = some f → f.body = some code →
    ∀ args, Static.Admissible p f args → Requires p f args → ∀ input,
      (∀ (b : Raw.Budget) (obs : Machine.Obs) w fuel oracle (tape : Machine.Tape obs),
        let init : HostReserve.VC.Input := ⟨i,args,b,fuel,next,w,input⟩
        Safe bs p ids (actual init oracle tape) f (drivers obs init)) ∧
      (f.mayDiverge = false → ∃ d s, ∀ b : Raw.Budget,
        d ≤ b.depth → s ≤ b.steps → ∀ (obs : Machine.Obs) w fuel, threshold b ≤ fuel →
        ∀ oracle (tape : Machine.Tape obs),
          Returned bs p (actual ⟨i,args,b,fuel,next,w,input⟩ oracle tape) f)

def Correct (bs : List UInt8) (p : Schema.Program) (ids : List Nat)
    (drivers : Coverage.Drivers) : Prop :=
  (∀ q, Raw.Represents bs q ↔ q = p) ∧ (∃ m, Goal.Follows p m) ∧
  ∀ m, Goal.Follows p m → @HostReserve.VC.Package.TranscriptDeclarations m p ∧
    @Table m bs p ids drivers

def Partial (p : Schema.Program) (ids : List Nat) : Prop :=
  ∀ (i : Nat) (f : Func), p.fns[i]? = some f → i ∈ ids → f.mayDiverge = true

theorem table (outside : Mixed.Outside (@Carried) bs p ids)
    (jobs : Partial p ids)
    (ok : Mixed.Certified (@Carried) bs p drivers) : Correct bs p ids drivers := by
  refine ⟨outside.1,outside.2.1,?_⟩
  intro m eqs
  letI : Meaning := m
  refine ⟨(ok.1.2.2 m eqs).1,?_⟩
  intro next i f body idx executable args good pre input
  constructor
  · intro b obs w fuel oracle tape
    let req := actual ⟨i,args,b,fuel,next,w,input⟩ oracle tape
    exact safe (a := req) outside eqs idx executable good pre
      (ok.request (a := req) eqs idx executable good pre)
  intro must
  have direct : i ∉ ids := by
    intro inside
    rw [jobs i f idx inside] at must
    contradiction
  obtain ⟨d,s,wide⟩ := (outside.2.2 m eqs next i direct f body idx executable args good pre input).2 must
  exact ⟨d,s,fun b deep long obs w fuel room oracle tape =>
    finished (wide b deep long obs w fuel room oracle tape)⟩

#print axioms table
end Makoto.S1.Cooperative.Network.Typed.Clock.Package
