import HostTypedClockPrefixAccount

/-! Replay through the final live instruction. On a charged refusal
    the next scheduler transition observes the same trap, ticks, time
    and host log. Running out of driver fuel issues no transition. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock.Prefix
open Schema HostLive Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {obs : Machine.Obs} {o : HostBox.Oracle} {p : Schema.Program} {f : Func}
    {b : Raw.Budget} {q z : Raw.Config Raw.Window} {s u : HostBox.Memory obs}
    {d : HostBox.Change obs} {k : StmtKind} {n site ticks : Nat}

variable {C : Type} {xs : List Turn} {a : HostBox.Request obs}

def TrapAt (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget)
    (codes : Codes Raw.Full.Value) (seed : Seed) (t : Meter) (z : Raw.Config C)
    (ticks : Nat) (why : Raw.Trap) :=
  let y := tick cur p b codes (single seed t z) (encode Raw.Full.unit {})
  y.pool.stop = .fault why ∧ y.pool.spent = ticks ∧ y.pool.now = t.now ∧ y.pool.log = t.log

private theorem observing (seed : Seed) (t : Meter) (z : Raw.Config Raw.Window) :
    Network.observe Raw.machine (single seed t z) =
      single seed t (Raw.erase Raw.machine z) := by
  refine congrArg (System.mk _) ?_
  funext i
  by_cases h : i = 1 <;> simp [single,h]

private theorem mirrored {why : Raw.Trap} (fault : Faulted p b z ticks why)
    (codes : Codes Raw.Full.Value) (seed : Seed) (t : Meter) :
    TrapAt Raw.machine p b codes seed t z ticks why ∧
    TrapAt Raw.source p b codes seed t (Raw.erase Raw.machine z) ticks why := by
  refine ⟨fault codes seed t,?_⟩
  unfold TrapAt
  rw [← observing,← Network.simulation]
  exact fault codes seed t

def Ending (p : Schema.Program) (b : Raw.Budget) (fuel : Nat)
    (codes : Codes Raw.Full.Value) (seed : Seed) (t : Meter) (z : Raw.Config Raw.Window)
    (ticks : Nat) : Prop :=
  (fuel = 0 ∧ ticks = z.ticks) ∨
  (0 < fuel ∧ ∃ why, (why = Raw.Trap.steps ∨ why = .depth) ∧
    TrapAt Raw.machine p b codes seed t z ticks why ∧
    TrapAt Raw.source p b codes seed t (Raw.erase Raw.machine z) ticks why)

theorem Cause.ending (why : Cause p f b o n z u site ticks)
    (codes : Codes Raw.Full.Value) (seed : Seed) (t : Meter) :
    Ending p b n codes seed t z ticks := by
  rcases why.2 with early|⟨positive,_⟩
  · exact .inl early
  refine .inr ⟨positive,?_⟩
  rcases why.faulted positive with ⟨_,step⟩|⟨_,depth⟩
  · exact ⟨_,.inl rfl,mirrored step codes seed t⟩
  · exact ⟨_,.inr rfl,mirrored depth codes seed t⟩

def Last (p : Schema.Program) (a : HostBox.Request obs) (f : Func)
    (q : Raw.Config Raw.Window) (s : HostBox.Memory obs) (xs : List Turn)
    (z : Raw.Config Raw.Window) (ticks : Nat) : Prop :=
  ∀ codes seed,
    (forecast codes {} (xs.map Prod.fst) = none ∧
      Clash Raw.machine (HostReserve.engine obs a.oracle) HostBox.Memory.host p f a.budget
        codes seed Raw.Full.unit q s xs) ∨
    ∃ t, forecast codes {} (xs.map Prod.fst) = some t ∧
      let ys := responses Raw.Full.unit xs
      Network.run Raw.machine p a.budget codes (initial Raw.machine p a.fid seed) ys =
        single seed t z ∧
      Network.run Raw.source p a.budget codes (initial Raw.source p a.fid seed) ys =
        single seed t (Raw.erase Raw.machine z) ∧
      Ending p a.budget (a.fuel-xs.length) codes seed t z ticks

theorem last (hit : Raw.beginAt Raw.machine p a.fid = some q)
    (path : Trail Raw.machine (HostReserve.engine obs a.oracle) HostBox.Memory.host p f
      a.budget q s xs z u)
    (why : Cause p f a.budget a.oracle (a.fuel-xs.length) z u site ticks) :
    Last p a f q s xs z ticks := by
  have source : Raw.beginAt Raw.source p a.fid = some (Raw.erase Raw.machine q) := by
    rw [← Raw.initial Raw.machine,hit]
    rfl
  intro codes seed
  have compat := allocating obs a.oracle
  cases expected : forecast codes {} (xs.map Prod.fst) with
  | none => exact .inl ⟨rfl,path.clash compat expected seed Raw.Full.unit⟩
  | some t =>
    have both := path.both compat expected seed Raw.Full.unit
    refine .inr ⟨t,rfl,?_⟩
    dsimp only
    rw [Typed.start seed hit,Typed.start seed source]
    exact ⟨both.1,both.2,why.ending codes seed t⟩

#print axioms Cause.ending
#print axioms last
end Makoto.S1.Cooperative.Network.Typed.Clock.Prefix
