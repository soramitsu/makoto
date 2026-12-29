import HostCellPostCountTrace

/-! One driver for all ordinary worker instructions, nested calls and
    host replies up to a selected boundary. Each step uses the current
    world, tape, activation and remaining stack on the same clock. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

abbrev eng := HostLive.Machine.engine emptyObs

def aligned (b : Raw.Budget) (c : Config) (m : Mem) : Bool :=
  c.live.fid == m.calls.live.fid && c.saved.map (·.fid) == m.calls.saved.map (·.fid) &&
  m.calls.depth + 1 == b.depth && !c.live.unlock && c.saved.all (!·.unlock)

structure Active (b : Raw.Budget) (c : Config) (m : Mem) : Prop where
  current : c.live.fid = m.calls.live.fid
  saved : c.saved.map (·.fid) = m.calls.saved.map (·.fid)
  sync : Calls.Synced b c m.calls

variable {b : Raw.Budget} {p : Schema.Program} {c y : Config} {m u : Mem} {f : Func}
    {n : Nat}

theorem active (ok : aligned b c m = true) : Active b c m := by
  simp only [aligned,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨cur,saved⟩,depth⟩,free⟩,rest⟩ := ok
  exact ⟨cur,saved,by simpa using congrArg List.length saved,depth,free,rest⟩

def run (p : Schema.Program) (f : Func) (b : Raw.Budget) : Nat → Config → Mem → Option (Config × Mem)
  | 0,c,m => if aligned b c m && eng.shape p f m then some (c,m) else none
  | n+1,c,m => do
    guard (aligned b c m && eng.shape p f m && !spent Raw.machine b c)
    let .ok ⟨u,d,none⟩ := effectAt Raw.machine eng p f m c.live.stack | none
    let e := Raw.step Raw.machine p b d c
    let .running := e.status | none
    run p f b n e.state u

structure Path (p : Schema.Program) (f : Func) (b : Raw.Budget) (n : Nat)
    (c : Config) (m : Mem) (y : Config) (u : Mem) : Prop where
  beginAt : Active b c m
  typed : eng.shape p f m = true
  finish : Active b y u
  post : eng.shape p f u = true
  live : Live Raw.machine eng p f b n c m y u

theorem traced (ok : run p f b n c m = some (y,u)) : Path p f b n c m y u := by
  induction n generalizing c m with
  | zero =>
    rw [run] at ok
    split at ok <;> try contradiction
    rename_i check
    obtain ⟨entry,shape⟩ := Bool.and_eq_true_iff.mp check
    cases ok
    exact ⟨active entry,shape,active entry,shape,.here _ _⟩
  | succ n ih =>
    rw [run] at ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true] at ok
    obtain ⟨_,⟨⟨entry,shape⟩,_⟩,step⟩ := ok
    split at step <;> try contradiction
    rename_i s a data
    split at step <;> try contradiction
    rename_i ctrl
    have path := ih step
    exact ⟨active entry,shape,path.finish,path.post,
      .more (d := ⟨s,a,none⟩) ⟨data,path.typed,ctrl,rfl⟩ path.live⟩

#print axioms traced

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous
