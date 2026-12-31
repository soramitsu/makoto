import HostProjectedCallsProgress

/-! Every prefix preserves all saved loan contracts. At any refusal
    identify the last valid stack and distinguish actual depth, tick
    or fuel exhaustion from a genuine checked-index fault. -/
namespace Makoto.S1.HostReserve.Projected.CallsFlow
open Schema Raw Full HostLive HostBox StaticBox
open StaticBox.Lap.Nested
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st u v w inv back : Static.St}
    {op : StmtKind} {site tick depth n : Nat} {loc : Schema.Span} {post : Option Static.St}
    {xs ys code : Block} {cond : Schema.Operand} {l : Raw.Loop}
variable {g root : Func} {ids : List Nat} {i j : Nat} {dst : Option Nat} {args : List Arg}
    {ghosts : List Spec} {x y : Window} {k : Spine Window}
variable {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs}
    {saved : List (Raw.Frame Window)} {L : Nat → Nat} {fid : Nat} {c : Config Window}

variable {t : Config Window} {fuel ticks : Nat} {why : Full.Fault}

theorem preserved (table : Family p ids)
    (path : Live machine (engine obs a.oracle) p root a.budget n c m t z)
    (ready : Ready p ids root a c m) (stock : n ≤ m.stock.length) :
    Ready p ids root a t z := by
  induction path with
  | here => exact ready
  | @more n c t m z d go _ ih =>
    have used := budget (Live.more go (.here _ _))
    have paid := Full.unspent (.inl go.2.2.1)
    have effect := go.1
    cases progress table ready paid (by omega) with
    | go ok later =>
      rw [ok.1] at effect
      cases effect
      exact ih later (by omega)
    | done hit _ _ _ _ =>
      rw [hit] at effect
      cases effect
      have no := go.2.2.2
      contradiction
    | depth _ _ hit | fault _ hit => rw [hit] at effect; contradiction

def Reason (a : Request obs) (fuel : Nat) (c : Config Window)
    (m : HostBox.Memory obs) (why : Full.Fault) : Prop :=
  (why = .limit ∧ (fuel = 0 ∨ spent machine a.budget c = true ∨
    (c.saved.length+1 = a.budget.depth ∧ m.host.calls.room = 0))) ∨
  (why = .bounds ∧ Flow.Bad c m)

theorem stopped (table : Family p ids) (ready : Ready p ids root a c m)
    (stock : fuel ≤ m.stock.length)
    (stop : Stops machine (engine obs a.oracle) p root a.budget fuel c m why site ticks) :
    Reason a fuel c m why := by
  rcases stop.2 with ⟨rfl,reason,_⟩|⟨left,_,bad⟩
  · exact .inl ⟨reason,.inl rfl⟩
  unfold Fails at bad
  cases paid : spent machine a.budget c with
  | true => rw [if_pos paid] at bad; exact .inl ⟨bad,.inr (.inl paid)⟩
  | false =>
    rw [if_neg (by simp [paid])] at bad
    cases progress table ready paid (by omega) with
    | go go _ =>
      simp only [go.1,go.2.1,if_true,go.2.2.1,go.2.2.2] at bad
    | done hit shape event final _ =>
      simp only [hit] at bad
      change (if Calls.shape p _ = true then _ else _) at bad
      rw [if_pos shape] at bad
      simp only [event] at bad
      have no := bad.1
      change Calls.finish p _ _ = false at no
      rw [final] at no
      contradiction
    | depth height empty hit =>
      rw [hit] at bad
      exact .inl ⟨bad,.inr (.inr ⟨height,empty⟩)⟩
    | fault outside hit =>
      rw [hit] at bad
      exact .inr ⟨bad,outside⟩

theorem failure (table : Family p ids) (ready : Ready p ids root a c m)
    (stock : fuel ≤ m.stock.length)
    (bad : drive machine (engine obs a.oracle) p root a.budget fuel c m = .rejected why site ticks) :
    ∃ n t z, n ≤ fuel ∧ Live machine (engine obs a.oracle) p root a.budget n c m t z ∧
      Ready p ids root a t z ∧ Stops machine (engine obs a.oracle) p root a.budget
        (fuel-n) t z why site ticks ∧ Reason a (fuel-n) t z why := by
  obtain ⟨n,t,z,le,path,stop⟩ := Full.locateFailure bad
  have still := preserved table path ready (by omega)
  have consumed := budget path
  exact ⟨_,_,_,le,path,still,stop,stopped table still (by omega) stop⟩

#print axioms preserved
#print axioms stopped
#print axioms failure
end Makoto.S1.HostReserve.Projected.CallsFlow
