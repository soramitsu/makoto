import HostTaskVariableLead

/-! Extend a successful read from the loop header back
    across setup. Time starts earlier, and the same call and
    status are rechecked. Charge discovery fuel separately. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
open Schema Raw.Full
open Mutex (Start generic)
open Mutex.Accept
open Constructor.Entry.Dispatch.Rules.Levels.Coverage (Clock.replayAt)
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Relay.Entry.Suffix (seen asked)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Discovery

variable {p : Schema.Program} {f : Func} {b u : Raw.Budget}
    {q v w : Start} {xs : List Nat} {i n : Nat} {x : Int} {flag : Bool}

variable {ys : List Nat}

theorem Lead.extend (lead : Lead p b f xs q v) (tail : Path p b f ys v w) :
    Path p b f (xs++ys) q w := by
  have scan := lead.scan ys.length
  rw [tail.found (Nat.le_refl _),Option.map_some] at scan
  obtain ⟨_,z,path⟩ := scanned scan
  have same := path.replay
  rw [lead.replay,tail.replay] at same
  cases same
  exact path

theorem Lead.forward (lead : Lead p b f xs q v) (source : p.fns[10]? = some f)
    (valid : eligible q = true)
    (ticks : q.ctrl.ticks ≤ v.ctrl.ticks)
    (events : v.data.host.world = q.data.host.world)
    (size : xs.length+n ≤ 48)
    (short : (discover p b f n v).isSome = true)
    (hit : receive p b v = some (flag,w,x)) :
    receive p b q = some (flag,w,x) := by
  obtain ⟨ys,discovered⟩ := Option.isSome_iff_exists.mp short
  obtain ⟨bound,_,path⟩ := scanned discovered
  have yes := witness.mp hit
  obtain ⟨g,zs,slot,len,run,site,r,log,accept,status⟩ := yes.steps
  cases Option.some.inj (slot.symm.trans source)
  have same := path.found (by omega : ys.length ≤ 48)
  rw [run.found len] at same
  cases same
  refine witness.mpr ⟨valid,?_,yes.reply,yes.retry,?_,
    Nat.lt_of_le_of_lt ticks yes.time.1,yes.time.2⟩
  · exact ⟨_,_,source,by rw [List.length_append]; omega,lead.extend run,
      site,r,(lead.quiet _).trans log,accept,status⟩
  rw [yes.events,events]

#print axioms Lead.extend
#print axioms Lead.forward
end Discovery
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
