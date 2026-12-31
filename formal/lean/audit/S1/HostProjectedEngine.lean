import HostProjectedPrepare

/-! The engine handles a marked projection only where the former
    whole-local preparer rejects it. A successful effect conserves
    the full stack ledger, independently of a static certificate. -/
namespace Makoto.S1.HostReserve.Projected
open Schema Raw Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st mid u : Static.St} {s h t : Store}
    {k : StmtKind} {dst i fresh : Nat} {q : Schema.Place} {o : Schema.Operand}

variable {obs : Machine.Obs} {m : HostBox.Memory obs}
    {oracle : Heap.Oracle} {e : HostBox.Change obs}

def extra : StmtKind → Bool
  | .Call (some _) (.Fn _) [.Mut ⟨_,_::_⟩,.Value _] [] => true
  | _ => false

def perform (oracle : Heap.Oracle) (p : Schema.Program) (m : HostBox.Memory obs)
    (k : StmtKind) : X (HostBox.Change obs) :=
  if HostReserve.marked p k && extra k then
    match prepare p m.host.calls k,m.stock with
    | some (r,x),id::ids =>
      let d := choose (x.site r) (oracle m.next)
      match install m.host.calls.live.store r x d id with
      | some t => .ok {data := deliver m t d ids}
      | none => .error .invalid
    | some _,[] => .error .limit
    | none,_ => .error .invalid
  else HostReserve.perform oracle p m k

def engine (obs : Machine.Obs) (oracle : Heap.Oracle) :
    Engine (HostBox.Memory obs) Full.Value Full.Fault :=
  {HostReserve.engine obs oracle with perform := fun p _ => perform oracle p}

theorem prior (marked : HostReserve.marked p k = true) (projected : extra k = true)
    (oracle : Heap.Oracle) (m : HostBox.Memory obs) :
    HostReserve.perform oracle p m k = .error .invalid := by
  unfold HostReserve.perform
  rw [if_pos marked]
  unfold extra at projected
  split at projected <;> try contradiction
  rfl

theorem extendsSuccess (done : HostReserve.perform oracle p m k = .ok e) :
    perform oracle p m k = .ok e := by
  unfold perform
  split
  · rename_i enabled
    obtain ⟨marked,projected⟩ := Bool.and_eq_true_iff.mp enabled
    rw [prior marked projected] at done
    contradiction
  exact done

theorem casesOf (ok : perform oracle p m k = .ok e) :
    HostReserve.perform oracle p m k = .ok e ∨
    ∃ r x id ids t, prepare p m.host.calls k = some (r,x) ∧ m.stock = id::ids ∧
      let d := choose (x.site r) (oracle m.next)
      Wrote m.host.calls.live.store t r x d id ∧ e = {data := deliver m t d ids} := by
  unfold perform at ok
  split at ok
  · split at ok <;> try contradiction
    rename_i r x id ids prep stock
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i t wrote
    cases ok
    exact .inr ⟨r,x,id,ids,t,prep,stock,installed.mp wrote,rfl⟩
  exact .inl ok

theorem lawful (obs : Machine.Obs) (oracle : Heap.Oracle) : Lawful (engine obs oracle) where
  keeps p f m k e ok := by
    rcases casesOf ok with base|⟨r,x,id,ids,t,prep,stock,write,rfl⟩
    · exact (HostReserve.lawful obs oracle).keeps p f m k e base
    obtain ⟨_,clear,access⟩ := prepared prep
    exact access.kept clear write stock oracle
  lists p f m k e ok := by
    rcases casesOf ok with base|⟨r,x,id,ids,t,prep,_,_,rfl⟩
    · exact (HostReserve.lawful obs oracle).lists p f m k e base
    rw [(prepared prep).1]
    exact ⟨false,rfl⟩
  tests s c e ok := (HostReserve.lawful obs oracle).tests s c e ok

#print axioms prior
#print axioms extendsSuccess
#print axioms casesOf
#print axioms lawful
end Makoto.S1.HostReserve.Projected
