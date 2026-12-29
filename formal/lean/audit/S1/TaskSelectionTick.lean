import TaskSelectionExit

/-! A decision must name a live thread. A missing decision has
    no result. In particular it cannot simulate an exit or a fault. -/
namespace Makoto.S1.Tasks.Selection.Terminal
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {Q V F : Type} {m : Machine Q V F} {r u : Pool Q V} {i tag : Nat}
    {a : Action Q V F} {out : State Q V F}

variable [DecidableEq V] {fromState : State Q V F} {resp : Response V F}

abbrev Decision (V F : Type) := TaskId × Response V F

def runOne (m : Machine Q V F) (s : State Q V F) (d : Decision V F) :
    Option (State Q V F) :=
  match s with
  | .running pool =>
    match pool.tasks.read d.1 with
    | some (.live t q) => applyAt m pool d.1 t d.2 (m.dispatch q)
    | _ => none
  | _ => none

def Valid (m : Machine Q V F) (s : State Q V F) (d : Decision V F) : Prop :=
  match s with
  | .running pool => ∀ t q, pool.tasks.read d.1 = some (.live t q) →
      Licit pool d.2 (m.dispatch q)
  | _ => False

theorem tick : Step m fromState out ↔
    ∃ d, Valid m fromState d ∧ runOne m fromState d = some out := by
  constructor
  · intro go
    cases go with
    | @schedule pool i t q dest live act =>
      obtain ⟨c,ok,hit⟩ := emitted act
      refine ⟨(i,c),?_,by simp only [runOne,live,hit]⟩
      intro t' q' other
      change pool.tasks.read i = some (.live t' q') at other
      rw [live] at other
      cases other
      exact ok
  · rintro ⟨d,valid,hit⟩
    cases fromState with
    | exit | fault => contradiction
    | running pool =>
      rw [runOne] at hit
      cases active : pool.tasks.read d.1 with
      | none => rw [active] at hit; contradiction
      | some th =>
        cases th with
        | done => rw [active] at hit; contradiction
        | live t q =>
          rw [active] at hit
          exact .schedule active (sound (valid t q active) hit)

theorem continuing {c : Choice V} :
    runOne m (.running r) (i,.normal c) = some (.running u) ↔
      select m r i c = some u := by
  simp only [runOne,select]
  cases r.tasks.read i with
  | none => simp
  | some th =>
    cases th with
    | done => simp
    | live t q =>
      change applyAt m r i t (.normal c) (m.dispatch q) = some (.running u) ↔
        next m r i t c (m.dispatch q) = some u
      rw [applyAt]
      cases next m r i t c (m.dispatch q) with
      | some => simp
      | none =>
        cases m.dispatch q <;> simp [stop]

#print axioms tick
#print axioms continuing

end Makoto.S1.Tasks.Selection.Terminal
