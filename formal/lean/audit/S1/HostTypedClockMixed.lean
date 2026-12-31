import HostTypedClockAccept
import HostTypedReserveRun
import HostTypedMixed

/-! The two control representations see the same checked clock calls,
    including those made across a nested allocation. Attach that exact
    agreement to every completed mixed entry, without a declaration ban. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock
open Schema HostLive
open Raw.Full (number)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C : Type} {obs : Machine.Obs} {cur : Raw.Cursor C}
    {p : Schema.Program} {f : Func} {b : Raw.Budget}
    {m : Machine.Memory obs} {d : Machine.Change obs} {q : Raw.Config C}
    {r : Reading}

theorem inspectSource (cur : Raw.Cursor C) (p : Schema.Program)
    (q : Raw.Config C) (m : Machine.Memory obs) :
    inspect Raw.source p (Raw.erase cur q) m = inspect cur p q m := by
  simp only [inspect,Raw.erase,Raw.eraseFrame]
  cases q.live.stack with
  | nil => rfl
  | cons k tail =>
    cases k with
    | loop => rfl
    | block code =>
      simp only [List.map_cons,Raw.eraseCont,Raw.source]
      rw [← cur.current code]
      cases cur.fetch code <;> rfl

theorem readingsSource {S : Type} (view : S → Machine.Memory obs)
    (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget)
    (q : Raw.Config C) (s : S) (xs : List Raw.Advice) (us : List S) :
    readings view Raw.source p b (Raw.erase cur q) s xs us =
      readings view cur p b q s xs us := by
  induction xs generalizing q s us with
  | nil => cases us <;> rfl
  | cons a xs ih =>
    cases us with
    | nil => rfl
    | cons u us =>
      simp only [readings,inspectSource,← Raw.simulation cur,Raw.observe,ih]

variable {a : HostBox.Request obs} {out : Out Raw.Window (HostBox.Memory obs)}

def Carried (p : Schema.Program) (a : HostBox.Request obs)
    (out : Out Raw.Window (HostBox.Memory obs)) : Prop :=
  ∃ f q m, p.fns[a.fid]? = some f ∧ Raw.beginAt Raw.machine p a.fid = some q ∧
    Raw.Full.Calls.prepare p f a.args = some m ∧
    let store := HostBox.start a f m
    let rs := readings HostBox.Memory.host Raw.machine p a.budget q store out.choices out.history
    out.choices ≠ [] ∧ rs.length = out.choices.length ∧
    ∀ codes seed idle,
      let xs := answers idle out.value rs out.choices
      let endAt := forecast codes {} rs
      let ma := initial Raw.machine p a.fid seed
      let so := initial Raw.source p a.fid seed
      reservePlay a.oracle Raw.machine p f a.budget codes idle a.fuel ma store =
        endAt.map (fun u => ⟨terminal seed u out.value out.state.ticks,out.memory,xs,out.history⟩) ∧
      reservePlay a.oracle Raw.source p f a.budget codes idle a.fuel so store =
        endAt.map (fun u => ⟨terminal seed u out.value out.state.ticks,out.memory,xs,out.history⟩) ∧
      ∀ u, endAt = some u →
        run Raw.machine p a.budget codes ma xs = terminal seed u out.value out.state.ticks ∧
        run Raw.source p a.budget codes so xs = terminal seed u out.value out.state.ticks

theorem carried (ok : HostReserve.enter p a = .success out) : Carried p a out := by
  obtain ⟨f,q,m,index,hit,init,done⟩ := reserveOpened ok
  have atSource : Raw.beginAt Raw.source p a.fid = some (Raw.erase Raw.machine q) := by
    rw [← Raw.initial Raw.machine,hit]
    rfl
  have sourceRun : Raw.Full.drive Raw.source (HostReserve.engine obs a.oracle) p f a.budget
      a.fuel (Raw.erase Raw.machine q) (HostBox.start a f m) =
      .success ⟨Raw.erase Raw.machine out.state,out.memory,out.value,out.choices,out.history⟩ := by
    rw [← Raw.Full.simulates,done]
    rfl
  let unit := Raw.Full.unit
  obtain ⟨nonempty,len,_⟩ := reservePlayback done ⟨unit,unit,unit⟩ 0 unit {}
  refine ⟨f,q,m,index,hit,init,nonempty,len,?_⟩
  intro codes seed idle
  obtain ⟨_,_,ma,actual⟩ := reservePlayback done codes seed idle {}
  obtain ⟨_,_,so,model⟩ := reservePlayback sourceRun codes seed idle {}
  simp only [readingsSource] at so model
  dsimp only
  rw [Typed.start seed hit,Typed.start seed atSource]
  exact ⟨ma,so,fun u valid => ⟨actual u valid,model u valid⟩⟩

theorem realizes : Mixed.Realizes (@Carried) := fun ok => carried ok

#print axioms inspectSource
#print axioms readingsSource
#print axioms carried
#print axioms realizes
end Makoto.S1.Cooperative.Network.Typed.Clock
