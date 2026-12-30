import HostProjectedCursorPair
import HostTypedReserveRun

/-! Connect both cursor executions to the actual allocating driver.
    A zero depth budget stops before the first frame. Any other limit
    has a precise common location in the two running machines. -/
namespace Makoto.S1.HostReserve.Projected.OrdinaryBodies.Dual
open Schema Raw Raw.Full Cooperative.Network
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {obs : HostLive.Machine.Obs} {p : Schema.Program} {f : Func}
    {a : HostBox.Request obs} {out : Answer Raw.Window (HostBox.Memory obs) Full.Value}

def Start (p : Schema.Program) (f : Func) (a : HostBox.Request obs)
    (q : Config Window) (store : Store) :=
  0 < a.budget.depth ∧ p.fns[a.fid]? = some f ∧
  beginAt machine p a.fid = some q ∧ beginAt source p a.fid = some (erase machine q) ∧
  Calls.prepare p f a.args = some store

def Driven (p : Schema.Program) (f : Func) (a : HostBox.Request obs)
    (out : Answer Window (HostBox.Memory obs) Full.Value) :=
  let eng := HostReserve.engine obs a.oracle
  ∃ q store, Start p f a q store ∧
    let mem := HostBox.start a f store
    Recorded.Trace machine eng p f a.budget a.fuel q mem out ∧
    Full.Correct machine eng p f a.budget q mem out ∧
    Full.Correct source eng p f a.budget (erase machine q) mem (Recorded.erased machine out)

theorem driven (idx : p.fns[a.fid]? = some f) (ok : HostReserve.enter p a = .success out) :
    Driven p f a out := by
  have depth : 0 < a.budget.depth := by
    apply Nat.pos_of_ne_zero
    intro zero
    simp [HostReserve.enter,zero] at ok
  obtain ⟨g,q,store,found,hit,init,run⟩ := Typed.reserveOpened ok
  have eq := Option.some.inj (found.symm.trans idx)
  subst g
  have start := Calls.bootFirst (fid := a.fid) (b := a.budget) (input := a.input) init
  have distinct : ((HostReserve.engine obs a.oracle).books (HostBox.start a f store)).Nodup :=
    HostBox.fresh (by rw [start.1]; exact start.2) a.oracle a.next a.fuel
  have pair := Recorded.paired run
  have law := HostReserve.lawful obs a.oracle
  have both := pair.2.2.2.1 a.fuel pair.2.1
  refine ⟨q,store,⟨depth,idx,hit,?_,init⟩,pair,Full.correct law distinct run,
    Full.correct law distinct both.2⟩
  rw [← Raw.initial machine,hit]
  rfl

def Limited (p : Schema.Program) (f : Func) (a : HostBox.Request obs) (site ticks : Nat) :=
  (a.budget.depth = 0 ∧ site = 0 ∧ ticks = 0) ∨
  ∃ q store, Start p f a q store ∧
    Recorded.Refused machine (HostReserve.engine obs a.oracle) p f a.budget
      a.fuel q (HostBox.start a f store) .limit site ticks

theorem limited {site ticks : Nat} (idx : p.fns[a.fid]? = some f)
    (bad : HostReserve.enter p a = .rejected .limit site ticks) :
    Limited p f a site ticks := by
  unfold HostReserve.enter at bad
  rw [idx] at bad
  split at bad
  · cases bad
    exact .inl ⟨by assumption,rfl,rfl⟩
  rename_i room
  cases hit : beginAt machine p a.fid with
  | none => simp [hit] at bad
  | some q =>
    cases init : Calls.prepare p f a.args with
    | none => simp [hit,init] at bad
    | some store =>
      simp only [hit,init] at bad
      refine .inr ⟨q,store,⟨Nat.pos_of_ne_zero room,idx,hit,?_,init⟩,Recorded.refused bad⟩
      rw [← Raw.initial machine,hit]
      rfl

#print axioms driven
#print axioms limited
end Makoto.S1.HostReserve.Projected.OrdinaryBodies.Dual
