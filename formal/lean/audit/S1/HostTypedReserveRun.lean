import HostReserveRun
import HostTypedWorker
namespace Makoto.S1.Cooperative.Network.Typed
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {obs : HostLive.Machine.Obs} {p : Schema.Program} {a : HostBox.Request obs}
    {out : Raw.Full.Answer Raw.Window (HostBox.Memory obs) Raw.Full.Value}

/-- The two cursors agree on a completed mixed execution. The typed
    result retains the host world and tape, allocation cursor, unused
    stock, input stream and call stack at every prefix. -/
def ReserveScheduled (p : Schema.Program) (a : HostBox.Request obs)
    (codes : Codes Raw.Full.Value) (seed : Seed)
    (out : Raw.Full.Answer Raw.Window (HostBox.Memory obs) Raw.Full.Value) :=
  let xs := supply Raw.Full.unit out.value out.choices
  let engine := HostReserve.engine obs a.oracle
  ∃ f q m, p.fns[a.fid]? = some f ∧ Raw.beginAt Raw.machine p a.fid = some q ∧
    Raw.Full.Calls.prepare p f a.args = some m ∧
    let store := HostBox.start a f m
    play Raw.machine engine p f a.budget codes Raw.Full.unit a.fuel (initial Raw.machine p a.fid seed) store =
      some ⟨final seed out.value out.state.ticks,out.memory,xs,out.history⟩ ∧
    play Raw.source engine p f a.budget codes Raw.Full.unit a.fuel (initial Raw.source p a.fid seed) store =
      some ⟨final seed out.value out.state.ticks,out.memory,xs,out.history⟩ ∧
    run Raw.machine p a.budget codes (initial Raw.machine p a.fid seed) xs =
      final seed out.value out.state.ticks ∧
    run Raw.source p a.budget codes (initial Raw.source p a.fid seed) xs =
      final seed out.value out.state.ticks

theorem reserveOpened (ok : HostReserve.enter p a = .success out) :
    ∃ f q m, p.fns[a.fid]? = some f ∧ Raw.beginAt Raw.machine p a.fid = some q ∧
      Raw.Full.Calls.prepare p f a.args = some m ∧
      Raw.Full.drive Raw.machine (HostReserve.engine obs a.oracle) p f a.budget a.fuel q
        (HostBox.start a f m) = .success out := by
  unfold HostReserve.enter at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i f q index hit
  split at ok <;> try contradiction
  rename_i m init
  exact ⟨f,q,m,index,hit,init,ok⟩

theorem mixedBoth
    (localOps : ∀ {C : Type} (cur : Raw.Cursor C) (f : Func),
      Local cur (HostReserve.engine obs a.oracle) p f)
    (ok : HostReserve.enter p a = .success out)
    (codes : Codes Raw.Full.Value) (seed : Seed) : ReserveScheduled p a codes seed out := by
  obtain ⟨f,q,m,index,hit,init,done⟩ := reserveOpened ok
  have atSource : Raw.beginAt Raw.source p a.fid = some (Raw.erase Raw.machine q) := by
    rw [← Raw.initial Raw.machine,hit]
    rfl
  have sourceRun : Raw.Full.drive Raw.source (HostReserve.engine obs a.oracle) p f a.budget
      a.fuel (Raw.erase Raw.machine q) (HostBox.start a f m) =
      .success ⟨Raw.erase Raw.machine out.state,out.memory,out.value,out.choices,out.history⟩ := by
    rw [← Raw.Full.simulates,done]
    rfl
  have law := HostReserve.lawful obs a.oracle
  obtain ⟨_,ma,actual⟩ := playback law (localOps _ _) done codes seed Raw.Full.unit
  obtain ⟨_,so,model⟩ := playback law (localOps _ _) sourceRun codes seed Raw.Full.unit
  refine ⟨f,q,m,index,hit,init,?_,?_,?_,?_⟩
  · rw [start seed hit]; exact ma
  · rw [start seed atSource]; exact so
  · rw [start seed hit]; exact actual
  · rw [start seed atSource]; exact model

#print axioms reserveOpened
#print axioms mixedBoth
end Makoto.S1.Cooperative.Network.Typed
