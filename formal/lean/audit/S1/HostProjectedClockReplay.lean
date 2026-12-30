import HostProjectedClockLaunch

/-! Both cursors read the same clock transcript. The scheduler
    stops at the accepted value, time and tick count whenever the host
    replies are compatible. A conflicting sleep makes both players fail. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock.Projection
open Schema HostLive HostReserve
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C : Type} {obs : Machine.Obs} {cur : Raw.Cursor C}
    {p : Schema.Program} {f : Func} {b : Raw.Budget}
    {a : HostBox.Request obs} {out : Output obs} {log : Result Raw.Window obs}
    {codes : Codes Raw.Full.Value} {seed : Seed} {bs : List UInt8}
    {oracle : HostBox.Oracle} {s : HostBox.Memory obs} {op : StmtKind}
    {n : Nat} {q : Raw.Config C}

def Played (p : Schema.Program) (a : HostBox.Request obs) (out : Output obs) : Prop :=
  ∃ rs, transcript p a out = some rs ∧ out.choices ≠ [] ∧ rs.length = out.choices.length ∧
    ∀ codes seed,
      let xs := answers Raw.Full.unit out.value rs out.choices
      let ma := launch Raw.machine p a codes seed
      let so := launch Raw.source p a codes seed
      (ma = none ↔ Incompatible codes {} rs) ∧
      (so = none ↔ Incompatible codes {} rs) ∧
      ∀ u, forecast codes {} rs = some u →
        ma = some (trace seed u out rs) ∧ so = some (trace seed u out rs) ∧
        run Raw.machine p a.budget codes (initial Raw.machine p a.fid seed) xs =
          terminal seed u out.value out.state.ticks ∧
        run Raw.source p a.budget codes (initial Raw.source p a.fid seed) xs =
          terminal seed u out.value out.state.ticks

theorem played (ok : Projected.enter p a = .success out) : Played p a out := by
  unfold Projected.enter at ok
  split at ok <;> try contradiction
  rename_i depth
  split at ok <;> try contradiction
  rename_i f q index hit
  split at ok <;> try contradiction
  rename_i m init
  have atSource : Raw.beginAt Raw.source p a.fid = some (Raw.erase Raw.machine q) := by
    rw [← Raw.initial Raw.machine,hit]
    rfl
  have sourceRun : Raw.Full.drive Raw.source (Projected.engine obs a.oracle) p f a.budget
      a.fuel (Raw.erase Raw.machine q) (HostBox.start a f m) =
      .success ⟨Raw.erase Raw.machine out.state,out.memory,out.value,out.choices,out.history⟩ := by
    rw [← Raw.Full.simulates,ok]
    rfl
  have sound := compatible obs a.oracle
  let unit := Raw.Full.unit
  obtain ⟨nonempty,len,_⟩ := playbackWith sound ok ⟨unit,unit,unit⟩ 0 unit {}
  refine ⟨_,?_,nonempty,len,?_⟩
  · simp [transcript,index,hit,init]
  intro codes seed
  obtain ⟨_,_,ma,actual⟩ := playbackWith sound ok codes seed Raw.Full.unit {}
  obtain ⟨_,_,so,model⟩ := playbackWith sound sourceRun codes seed Raw.Full.unit {}
  simp only [readingsSource] at so model
  simp only [launch,depth,index,hit,init,atSource,if_false,Typed.start seed hit,
    Typed.start seed atSource,show solo seed q = single seed {} q from rfl,
    show solo seed (Raw.erase Raw.machine q) = single seed {} (Raw.erase Raw.machine q) from rfl,
    ma,so,Option.map_eq_none_iff,refusalIff]
  refine ⟨trivial,trivial,?_⟩
  intro u ready
  rw [ready]
  exact ⟨rfl,rfl,actual u ready,model u ready⟩

theorem checked {ids : List Nat} {depth r : Nat} {code : Raw.Block}
    (ok : Projected.Lengths.qualify bs a ids depth n = some (p,f,code,r)) :
    ∃ out, Projected.entry bs a = .success out ∧ out.history.length ≤ r ∧
      Raw.Full.Static.Has p false f.ret out.value ∧ Played p a out := by
  obtain ⟨_,read,_,_,_,out,done,len,typed,_⟩ := Projected.Lengths.accepted ok
  refine ⟨out,done,len,typed,played ?_⟩
  simpa only [Projected.entry,read] using done

#print axioms played
#print axioms checked
end Makoto.S1.Cooperative.Network.Typed.Clock.Projection
