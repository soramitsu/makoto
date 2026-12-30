import HostTypedClockPrefixFault
import HostCellEntrySource

/-! At every reached allocation cut, retain the typed stack and actual
    oracle grants. Also keep the proposed ownership transfer for an
    effect which has not yet been committed. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock.Prefix
open Schema HostLive Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {obs : Machine.Obs} {o : HostBox.Oracle} {p : Schema.Program} {f : Func}
    {b : Raw.Budget} {q z : Raw.Config Raw.Window} {s u : HostBox.Memory obs}
    {d : HostBox.Change obs} {k : StmtKind} {n site ticks : Nat}

variable {a : HostBox.Request obs} {store : Store}

def Accounted (p : Schema.Program) (a : HostBox.Request obs) (f : Func)
    (q : Raw.Config Raw.Window) (store : Store) : Prop :=
  let start := HostBox.start a f store
  let eng := HostReserve.engine obs a.oracle
  ∀ k z u, Live Raw.machine eng p f a.budget k q start z u →
    Calls.Synced a.budget z u.host.calls ∧
    Raw.Full.valid eng p f start u ∧
    BoxOracle.Flow a.oracle (HostBox.box start) (HostBox.box u) ∧
    a.fuel ≤ u.stock.length + k ∧
    k + Raw.rank a.budget z ≤ Raw.rank a.budget q ∧
    ∀ d, effectAt Raw.machine eng p f u z.live.stack = .ok d → Proposed eng start d

theorem accounted (deep : 0 < a.budget.depth) (index : p.fns[a.fid]? = some f)
    (init : Raw.beginAt Raw.machine p a.fid = some q)
    (prep : Calls.prepare p f a.args = some store) : Accounted p a f q store := by
  have boot := Calls.bootFirst (fid := a.fid) (b := a.budget) (input := a.input) prep
  have unique : ((HostReserve.engine obs a.oracle).books (HostBox.start a f store)).Nodup :=
    HostBox.fresh (by rw [boot.1]; exact boot.2) a.oracle a.next a.fuel
  have shape : (HostReserve.engine obs a.oracle).shape p f (HostBox.start a f store) = true := by
    change Calls.engine.shape p f (Calls.boot f a.fid store a.budget a.input) = true
    rw [Calls.bootShape index]
    exact (Calls.prepared prep).2.2.2.2.2
  intro k y m path
  obtain ⟨typed,rank,proposed⟩ := preserved (HostReserve.lawful obs a.oracle) path shape unique
  have stock := HostReserve.budget path
  simp only [HostBox.start,HostBox.initial,List.length_range'] at stock
  exact ⟨aligned (Calls.bootSynced deep init) path,typed,
    StaticFlow.CellStep.Constructor.Entry.prefixFlow path,stock,rank,proposed⟩

theorem stopSource (stop : Stops Raw.machine (HostReserve.engine obs o) p f b n q s .limit site ticks) :
    Stops Raw.source (HostReserve.engine obs o) p f b n (Raw.erase Raw.machine q) s .limit site ticks := by
  obtain ⟨effect,place⟩ := fetching (cur := Raw.machine) (m := HostReserve.engine obs o)
    (p := p) (f := f) s q.live.stack
  simp only [Stops,Fails,spending,show (Raw.erase Raw.machine q).live.stack =
    q.live.stack.map (Raw.eraseCont Raw.machine) from rfl,effect,place,← Raw.simulation Raw.machine,
    Raw.observe]
  exact stop

private theorem rejectedHere (cause : Cause p f b o n q s site ticks) :
    drive Raw.machine (HostReserve.engine obs o) p f b n q s = .rejected .limit site ticks := by
  obtain ⟨rfl,⟨rfl,rfl⟩|⟨positive,rfl,_,reason⟩⟩ := cause
  · rfl
  cases n with
  | zero => contradiction
  | succ k =>
    rcases reason with ⟨over,_⟩|⟨room,bad,_⟩
    · simp only [drive,over,if_true]; rfl
    · simp [drive,room,bad]

/-- A live prefix followed by one of the resource conditions reconstructs
    the original refusal at the original site and tick. -/
theorem refused {fuel : Nat}
    (path : Live Raw.machine (HostReserve.engine obs o) p f b n q s z u)
    (room : n ≤ fuel) (stop : Cause p f b o (fuel-n) z u site ticks) :
    drive Raw.machine (HostReserve.engine obs o) p f b fuel q s = .rejected .limit site ticks := by
  induction path generalizing fuel with
  | here => simpa using rejectedHere stop
  | @more k q z s u d go _ ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨effect,shape,status,result⟩ := go
      have later := ih (fuel := fuel) (by omega) (by simpa using stop)
      simp only [drive,unspent (.inl status),Bool.false_eq_true,if_false,effect,shape,if_true,
        status,result,later,Outcome.before]

#print axioms accounted
#print axioms stopSource
#print axioms refused
end Makoto.S1.Cooperative.Network.Typed.Clock.Prefix
