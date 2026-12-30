import HostTypedClockPrefixCuts

/-! The typed call stack and the control stack remain aligned even across
    host operations, box draws and reservations. These three paths check
    the target declaration and never push a body. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock.Prefix
open Schema HostLive Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {obs : Machine.Obs} {o : HostBox.Oracle} {p : Schema.Program} {f : Func}
    {b : Raw.Budget} {q z : Raw.Config Raw.Window} {s u : HostBox.Memory obs}
    {d : HostBox.Change obs} {k : StmtKind} {n site ticks : Nat}

private def Leaf (p : Schema.Program) (s : HostBox.Memory obs) (k : StmtKind)
    (d : HostBox.Change obs) : Prop :=
  d.data.host.calls.saved = s.host.calls.saved ∧
  d.data.host.calls.room = s.host.calls.room ∧ d.advice = {} ∧
  ∃ dst i args ghosts g, k = .Call dst (.Fn i) args ghosts ∧
    p.fns[i]? = some g ∧ g.body = none

private def calls (d : HostBox.Change obs) : Calls.Change :=
  ⟨d.data.host.calls,d.advice,d.result⟩

private theorem leaf (ok : HostReserve.perform o p s k = .ok d) :
    Calls.perform p s.host.calls k = .ok (calls d) ∨ Leaf p s k d := by
  rcases HostReserve.casesOf ok with box | ⟨a,id,ids,ready,_,rfl⟩
  · unfold HostBox.perform at box
    split at box
    · split at box <;> try contradiction
      rename_i t allocated
      cases box
      simp only [HostBox.allocate,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Prod.exists] at allocated
      obtain ⟨g,_,l,i,x,pick,_,_,ty,input,_⟩ := allocated
      simp only [BoxOracle.inputType,Option.bind_eq_bind,Option.bind_eq_some_iff] at input
      obtain ⟨decl,idx,ok⟩ := input
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      simp only [Option.bind_eq_some_iff,Calls.guarded] at ok
      have tag : Calls.opOf decl = some .BoxTryNew := ok.choose_spec.1.1
      exact .inr ⟨rfl,rfl,rfl,_,_,_,_,decl,BoxOracle.listed pick,idx,Calls.opBody tag⟩
    cases host : Machine.perform p s.host k with
    | error => rw [host] at box; contradiction
    | ok reply =>
      rw [host] at box
      cases box
      unfold Machine.perform at host
      split at host
      · split at host <;> try contradiction
        rename_i g a check
        split at host <;> try contradiction
        cases host
        obtain ⟨_,args,kind,decl,idx,body⟩ := Machine.called check
        exact .inr ⟨rfl,rfl,rfl,_,_,_,_,decl,kind,idx,body⟩
      cases act : Calls.perform p s.host.calls k with
      | error => rw [act] at host; contradiction
      | ok result =>
        rw [act] at host
        cases host
        exact .inl rfl
  · obtain ⟨active,i,g,x,kind,_,idx,sig,_⟩ := ready.caller
    exact .inr ⟨rfl,rfl,rfl,_,_,_,_,g,kind,idx,(HostReserve.bodyless sig).2.1⟩

private theorem observed
    (ok : effectAt Raw.machine (HostReserve.engine obs o) p f s q.live.stack = .ok d) :
    effectAt Raw.machine Calls.engine p f s.host.calls q.live.stack = .ok (calls d) ∨
    ∃ code tail stmt next, q.live.stack = .block code :: tail ∧
      Raw.machine.fetch code = some (stmt,next) ∧ Leaf p s stmt.kind d := by
  match top : q.live.stack with
  | [] => rw [top] at ok; contradiction
  | .loop l phase _ :: _ =>
    rw [top] at ok
    cases phase <;> simp only [effectAt] at ok ⊢
    case head =>
      change HostBox.ordinary s (Machine.ordinary s.host
        (Calls.branch s.host.calls l.cond)) = .ok d at ok
      cases turn : Calls.branch s.host.calls l.cond with
      | error => rw [turn] at ok; contradiction
      | ok r => rw [turn] at ok; cases ok; exact .inl turn
    all_goals cases ok; exact .inl rfl
  | .block code :: tail =>
    rw [top] at ok
    simp only [effectAt] at ok ⊢
    cases found : Raw.machine.fetch code with
    | none => rw [found] at ok; cases ok; exact .inl rfl
    | some pair =>
      obtain ⟨stmt,next⟩ := pair
      rw [found] at ok
      rcases leaf (k := stmt.kind) (o := o) (p := p) (s := s) (d := d) ok with direct|word
      · exact .inl direct
      · exact .inr ⟨code,tail,stmt,next,rfl,found,word⟩

theorem synced (sync : Calls.Synced b q s.host.calls)
    (go : Go Raw.machine (HostReserve.engine obs o) p f b q s d) :
    Calls.Synced b (Raw.step Raw.machine p b d.advice q).state d.data.host.calls := by
  rcases observed (q := q) go.1 with plain |
    ⟨code,tail,stmt,next,top,fetch,saved,room,advice,dst,i,args,ghosts,g,kind,idx,body⟩
  · exact Calls.synced (d := calls d) sync ⟨plain,go.2⟩
  have quiet := Calls.quietStep (p := p) (b := b) top fetch (adv := d.advice)
    (by rw [advice]) (fun _ _ _ _ equal => by rw [kind] at equal; cases equal; exact ⟨g,idx,body⟩)
    (by simp [kind]) (by simp [kind])
  unfold Calls.Synced Calls.State.depth at sync ⊢
  rwa [quiet.1,quiet.2,saved,room]

theorem aligned (sync : Calls.Synced b q s.host.calls)
    (path : Live Raw.machine (HostReserve.engine obs o) p f b n q s z u) :
    Calls.Synced b z u.host.calls := by
  induction path with
  | here => exact sync
  | more first _ ih => exact ih (synced sync first)

#print axioms synced
#print axioms aligned
end Makoto.S1.Cooperative.Network.Typed.Clock.Prefix
