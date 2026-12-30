import HostProjectedFlowProgress

/-! All live prefixes through arbitrarily many iterations preserve their
    continuation derivations and vector labels. Classify the precise
    stopping point of every refusal, including fuel exhausted at a pop. -/
namespace Makoto.S1.HostReserve.Projected.Flow
open Schema Raw Full HostLive HostBox StaticBox
open StaticBox.Lap.Nested
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st u v w inv back : Static.St}
    {op : StmtKind} {site tick depth n : Nat} {loc : Schema.Span} {post : Option Static.St}
    {xs ys code : Block} {cond : Schema.Operand} {l : Raw.Loop}
variable {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs}
    {k : Spine Window} {x y : Window} {c : Config Window} {first : Bool}

variable {t : Config Window} {fuel ticks : Nat} {why : Full.Fault}

theorem preserved (decl : Calls.declared p f = true)
    (path : Live machine (engine obs a.oracle) p f a.budget n c m t z)
    (ready : Ready p f a c m) (stock : n ≤ m.stock.length) :
    Ready p f a t z := by
  induction path with
  | here => exact ready
  | @more n c t m z d go _ ih =>
    have used := budget (Live.more go (.here _ _))
    have paid := Full.unspent (.inl go.2.2.1)
    have effect := go.1
    cases progress decl ready paid (by omega) with
    | go ok later =>
      rw [ok.1] at effect
      cases effect
      exact ih later (by omega)
    | done hit _ _ _ _ =>
      rw [hit] at effect
      cases effect
      have no := go.2.2.2
      contradiction
    | fault _ hit => rw [hit] at effect; contradiction

def Reason (a : Request obs) (fuel : Nat) (c : Config Window)
    (m : HostBox.Memory obs) (why : Full.Fault) : Prop :=
  (why = .limit ∧ (fuel = 0 ∨ spent machine a.budget c = true)) ∨
  (why = .bounds ∧ Bad c m)

theorem stopped (decl : Calls.declared p f = true) (ready : Ready p f a c m)
    (stock : fuel ≤ m.stock.length)
    (stop : Stops machine (engine obs a.oracle) p f a.budget fuel c m why site ticks) :
    Reason a fuel c m why := by
  rcases stop.2 with ⟨rfl,reason,_⟩|⟨left,_,bad⟩
  · exact .inl ⟨reason,.inl rfl⟩
  unfold Fails at bad
  cases paid : spent machine a.budget c with
  | true => rw [if_pos paid] at bad; exact .inl ⟨bad,.inr paid⟩
  | false =>
    rw [if_neg (by simp [paid])] at bad
    cases progress decl ready paid (by omega) with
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
    | fault outside hit =>
      rw [hit] at bad
      exact .inr ⟨bad,outside⟩

theorem failure (decl : Calls.declared p f = true) (ready : Ready p f a c m)
    (stock : fuel ≤ m.stock.length)
    (bad : drive machine (engine obs a.oracle) p f a.budget fuel c m = .rejected why site ticks) :
    ∃ n t z, n ≤ fuel ∧ Live machine (engine obs a.oracle) p f a.budget n c m t z ∧
      Ready p f a t z ∧ Stops machine (engine obs a.oracle) p f a.budget
        (fuel-n) t z why site ticks ∧ Reason a (fuel-n) t z why := by
  obtain ⟨n,t,z,le,path,stop⟩ := Full.locateFailure bad
  have still := preserved decl path ready (by omega)
  have consumed := budget path
  exact ⟨_,_,_,le,path,still,stop,stopped decl still (by omega) stop⟩

#print axioms preserved
#print axioms stopped
#print axioms failure
end Makoto.S1.HostReserve.Projected.Flow
