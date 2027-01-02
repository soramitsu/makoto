import WindowsLaunchTapeEntry
import WindowsLaunchCheck
import HostTypedClockMixed

/-! The budget bound from launch qualification also suffices for full
    replay on both cursors. A unit test uses its own original index. -/
namespace Makoto.S1.Cooperative.Network.Typed.LaunchTape
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
open Raw.Full Raw.Full.Goal WindowsSource.Launch
open HostReserve.Projected.OrdinaryBodies
open HostReserve.VC (actual)
open HostReserve.VC.Bound (threshold)

variable {bs : List UInt8} {p : Schema.Program} {ids : List Nat} {fid : Nat}
    {obs : HostBox.Obs} {req : HostBox.Request obs} {out : Result obs}

theorem fromBytes (read : Raw.decodeAll bs = some p) (clear : noTimers p = true)
    (ok : HostReserve.entry bs req = .success out) : Exact p req out := by
  apply fromEntry clear
  simpa only [HostReserve.entry,read] using ok

theorem checkIff {depth : Nat} (scan : Registry.check bs depth req.fid = some p)
    (clear : noTimers p = true) (c : Codes Raw.Full.Value) :
    check bs depth c req = some (p,out) ↔ HostReserve.entry bs req = .success out := by
  have read : Raw.decodeAll bs = some p := by
    simp only [Registry.check,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at scan
    obtain ⟨_,r,_,_,rfl⟩ := scan
    exact r
  simp only [HostReserve.entry,read]
  exact ⟨fun h => (checked.mp h).2.1,fun ok => fromLeaf scan ok (fromEntry clear ok c).1⟩

def Total (bs : List UInt8) (p : Schema.Program) (ids : List Nat) (fid : Nat) :=
  ∃ declared : Meaning, Follows p declared ∧ ∀ next input, ∃ d s, ∀ i f, p.fns[i]? = some f →
    ((i = fid ∧ i ∉ ids ∧ f.mayDiverge = false) ∨ f.test = true) →
    ∀ b : Raw.Budget, d ≤ b.depth → s ≤ b.steps →
      ∀ (host : HostLive.Machine.Obs) w fuel, threshold b ≤ fuel →
        ∀ oracle tape,
          let job := actual (obs := host) ⟨i,[],b,fuel,next,w,input⟩ oracle tape
          ∃ out, HostReserve.entry bs job = .success out ∧ Dual.Driven p f job out ∧
            Static.Has p false f.ret out.value ∧ (f.test = true → out.value = Raw.Full.unit) ∧
            @Raw.Full.Goal.Promises declared p f [] out.memory.host.calls.live.store out.value ∧
            Clock.Carried p job out ∧ (noTimers p = true → Exact p job out)

theorem total (read : Raw.decodeAll bs = some p)
    (done : Finished bs p ids fid) : Total bs p ids fid := by
  obtain ⟨m,law,starts⟩ := done
  refine ⟨m,law,?_⟩
  intro next input
  obtain ⟨depth,steps,finish⟩ := starts next input
  refine ⟨depth,steps,?_⟩
  intro i f idx selected b deep long host world fuel room oracle tape job
  obtain ⟨out,ran,drive,ty,unit,post⟩ :=
    finish i f idx selected b deep long host world fuel room oracle tape
  have run : HostReserve.enter p job = .success out := by
    simpa only [HostReserve.entry,read] using ran
  exact ⟨out,ran,drive,ty,unit,post,Clock.carried run,fun clear => fromBytes read clear ran⟩

#print axioms fromBytes
#print axioms checkIff
#print axioms total
end Makoto.S1.Cooperative.Network.Typed.LaunchTape
