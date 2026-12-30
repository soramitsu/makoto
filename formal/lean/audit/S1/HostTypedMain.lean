import HostTypedMainOutcomes

/-! Apply the decoded package contract to the executable entry with
    no supplied store or semantic interpretation. The allocation cursor
    and input oracle are fixed before choosing sufficient resource bounds.
    The world, observation type, host tape and allocation oracle remain
    arbitrary even after those bounds have been chosen. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock.Package
open Schema Raw.Full Raw.Full.Goal HostLive
open HostLive.StaticFlow.CellStep Constructor Constructor.Entry
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC (actual)
open HostReserve.VC.Bound (threshold)
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {ids : List Nat}
    {obs : Machine.Obs} {f : Func} {code : Raw.Block} {a : HostBox.Request obs}
    {d : Driver obs} {drivers : Coverage.Drivers} {fid : Nat}

def Main (bs : List UInt8) (p : Schema.Program) (ids : List Nat)
    (drivers : Coverage.Drivers) (fid : Nat) : Prop :=
  Correct bs p ids drivers ∧ p.entry = some fid ∧
  ∃ (f : Func) (code : Raw.Block), p.fns[fid]? = some f ∧ f.body = some code ∧
    f.params = [] ∧ f.requires = [] ∧
    ∀ (next : Nat) (input : Calls.Oracle),
      (∀ (b : Raw.Budget) (obs : Machine.Obs) w fuel oracle (tape : Machine.Tape obs),
        let init : HostReserve.VC.Input := ⟨fid,[],b,fuel,next,w,input⟩
        let req := actual init oracle tape
        Stores bs p req f ∧ Classified bs p ids req f (drivers obs init) ∧
        ∀ m, Goal.Follows p m → @Safe obs m bs p ids req f (drivers obs init)) ∧
      (f.mayDiverge = false → ∃ depth steps, ∀ b : Raw.Budget,
        depth ≤ b.depth → steps ≤ b.steps → ∀ (obs : Machine.Obs) w fuel, threshold b ≤ fuel →
        ∀ oracle (tape : Machine.Tape obs),
          let req := actual ⟨fid,[],b,fuel,next,w,input⟩ oracle tape
          ∃ out, Dispatch.read bs req = .ordinary (.success out) ∧ CompletedMain bs p req f out)

theorem main (proof : Correct bs p ids drivers) (entry : p.entry = some fid)
    (ok : mainCheck p fid = true) : Main bs p ids drivers fid := by
  obtain ⟨_,f,code,idx,has,params,pre,good,ready⟩ := opened ok
  refine ⟨proof,entry,f,code,idx,has,params,pre,?_⟩
  intro next input
  obtain ⟨m,eqs⟩ := proof.2.1
  letI : Meaning := m
  obtain ⟨all,total⟩ := (proof.2.2 m eqs).2 next fid f code idx has [] good (ready m) input
  constructor
  · intro b obs w fuel oracle tape
    have safety := all b obs w fuel oracle tape
    refine ⟨stores idx safety,classified rfl safety,?_⟩
    intro other follows
    exact ((proof.2.2 other follows).2 next fid f code idx has [] good (ready other)
      input).1 b obs w fuel oracle tape
  · intro mode
    obtain ⟨depth,steps,done⟩ := total mode
    refine ⟨depth,steps,?_⟩
    intro b deep enough obs w fuel room oracle tape
    exact completedMain (classified rfl (all b obs w fuel oracle tape))
      (done b deep enough obs w fuel room oracle tape)

#print axioms main
end Makoto.S1.Cooperative.Network.Typed.Clock.Package
