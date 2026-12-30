import HostTypedClockPrefixDepth

/-! Resource refusals after a valid start come only from driver fuel,
    the step budget or a nested call hitting the depth bound. Reservation
    cannot exhaust its identity stock while driver fuel remains. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock.Prefix
open Schema HostLive Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {obs : Machine.Obs} {o : HostBox.Oracle} {p : Schema.Program} {f : Func}
    {b : Raw.Budget} {q z : Raw.Config Raw.Window} {s u : HostBox.Memory obs}
    {d : HostBox.Change obs} {k : StmtKind} {n site ticks : Nat}

private theorem callOnly (stock : 0 < s.stock.length)
    (bad : HostReserve.perform o p s k = .error .limit) :
    Calls.perform p s.host.calls k = .error .limit := by
  unfold HostReserve.perform at bad
  split at bad
  · split at bad <;> cases bad
    rename_i empty
    rw [empty] at stock; contradiction
  unfold HostBox.perform at bad
  split at bad
  · split at bad <;> cases bad
  cases act : Machine.perform p s.host k with
  | ok => rw [act] at bad; contradiction
  | error e =>
    rw [act] at bad
    cases bad
    unfold Machine.perform at act
    split at act
    · split at act
      · cases act
      · split at act <;> cases act
    cases call : Calls.perform p s.host.calls k with
    | ok => rw [call] at act; contradiction
    | error => rw [call] at act; cases act; rfl

private theorem insideCall {stack : Raw.Spine Raw.Window} (stock : 0 < s.stock.length)
    (bad : effectAt Raw.machine (HostReserve.engine obs o) p f s stack = .error .limit) :
    effectAt Raw.machine Calls.engine p f s.host.calls stack = .error .limit := by
  match stack with
  | [] => cases bad
  | .loop l phase _ :: _ =>
    cases phase <;> simp only [effectAt] at bad ⊢ <;> try contradiction
    change HostBox.ordinary s (Machine.ordinary s.host (Calls.branch s.host.calls l.cond)) =
      .error .limit at bad
    cases act : Calls.branch s.host.calls l.cond with
    | ok => rw [act] at bad; contradiction
    | error => rw [act] at bad; cases bad; exact act
  | .block w :: _ =>
    simp only [effectAt] at bad ⊢
    cases fetched : Raw.machine.fetch w with
    | none => rw [fetched] at bad; contradiction
    | some pair =>
      obtain ⟨x,next⟩ := pair
      rw [fetched] at bad
      exact callOnly (k := x.kind) (o := o) (p := p) stock bad

def Cause (p : Schema.Program) (f : Func) (b : Raw.Budget) (o : HostBox.Oracle)
    (fuel : Nat) (q : Raw.Config Raw.Window) (s : HostBox.Memory obs) (site ticks : Nat) :=
  site = place Raw.machine q.live.stack ∧
    ((fuel = 0 ∧ ticks = q.ticks) ∨
      (0 < fuel ∧ ticks = q.ticks + 1 ∧ 0 < s.stock.length ∧
       ((spent Raw.machine b q = true ∧ (Raw.step Raw.machine p b {} q).status = .abort .steps) ∨
        (spent Raw.machine b q = false ∧
          effectAt Raw.machine (HostReserve.engine obs o) p f s q.live.stack = .error .limit ∧
          effectAt Raw.machine Calls.engine p f s.host.calls q.live.stack = .error .limit ∧
          s.host.calls.room = 0 ∧ q.saved.length + 1 = b.depth ∧
          (Raw.step Raw.machine p b {} q).status = .abort .depth))))

theorem causeIff (sync : Calls.Synced b q s.host.calls) (stock : 0 < n → 0 < s.stock.length) :
    Stops Raw.machine (HostReserve.engine obs o) p f b n q s .limit site ticks ↔
      Cause p f b o n q s site ticks := by
  constructor
  · rintro ⟨idx,⟨empty,_,tick⟩|⟨room,tick,fail⟩⟩
    · exact ⟨idx,.inl ⟨empty,tick⟩⟩
    refine ⟨idx,.inr ⟨room,tick,stock room,?_⟩⟩
    cases charged : spent Raw.machine b q with
    | true => exact .inl ⟨rfl,(exhausted (a := {}) rfl).mp charged⟩
    | false =>
      simp only [Fails,charged,Bool.false_eq_true,if_false] at fail
      split at fail
      · rename_i e bad
        subst e
        have core := insideCall (stock room) bad
        obtain ⟨halt,full⟩ := Calls.deepest sync charged core
        obtain ⟨len,height,_⟩ := sync
        simp only [Calls.State.depth] at height
        exact .inr ⟨rfl,bad,core,by omega,by omega,halt⟩
      · split at fail <;> try contradiction
        split at fail <;> try contradiction
        exact absurd fail.2 (by intro wrong; cases wrong)
  · rintro ⟨idx,⟨empty,tick⟩|⟨room,tick,_,reason⟩⟩
    · exact ⟨idx,.inl ⟨empty,rfl,tick⟩⟩
    refine ⟨idx,.inr ⟨room,tick,?_⟩⟩
    rcases reason with ⟨spent,_⟩|⟨free,failed,_⟩
    · simp only [Fails,spent,if_true]; rfl
    · simp [Fails,free,failed]

#print axioms causeIff
end Makoto.S1.Cooperative.Network.Typed.Clock.Prefix
