import WovenSchedule

/-! The inner countdown restarts on every visit of the outer loop,
even after a skipped second call. -/
namespace Makoto.S1.Woven
open Forest (Roots Action State Delta)

def Shape.nested (q : Shape) (body : Action) (fuel : Nat) : Action :=
  Grid.start 0 q.n (q.n+4) (Grid.start 5 (q.n+2) (q.n+7) body fuel) fuel

def Shape.run (q : Shape) (p : Schema.Program) (oracle : Heap.Oracle) :=
  q.nested (q.runBody p oracle)

structure Input (q : Shape) (s : Frame) (a : Roots) (i j : Nat) (x bias : Int) : Prop where
  ready : Ready q s a x
  outer : s q.n = some (.num .usize i)
  inner : s (q.n+2) = some (.num .usize j)
  factor : s (q.n+3) = some (.num .i64 bias)
  left : i ≤ q.u
  right : j ≤ q.v
  lo : q.low ≤ bias
  hi : bias ≤ q.high

def CorrectRun (q : Shape) (run : Heap.Oracle → Nat → Action) :=
  ∀ oracle s a i j x bias, Input q s a i j x bias → ∀ c fuel, max i j < fuel →
    let ks := q.schedule oracle x bias i j c a
    let result := effect q oracle x ks c a
    i*j ≤ ks.length ∧ ks.length ≤ i*(j*2) ∧ Within q ks ∧ Origin q oracle x ks c a result ∧
      ∃ t, run oracle fuel s c = some (t,c+ks.length) ∧ Ready q t result x ∧
        Delta q.n (q.n+4) q.stopSlot s t

def Shape.Correct (q : Shape) := ∀ p, interpret p = some q → CorrectRun q (q.run p)

variable {q : Shape} {p : Schema.Program} {s : Frame} {a : Roots} {i j c fuel : Nat}
  {x bias : Int} {oracle : Heap.Oracle}

theorem nested_ok (parsed : interpret p = some q) (safe : q.Safe)
    (start : Input q s a i j x bias) (enough : max i j < fuel) :
    Complete q oracle x (q.n+4) (q.run p oracle fuel) (q.schedule oracle x bias i j c a) s c a := by
  have cap := (checked parsed).2.1
  have u := cap.2.2.1
  have v := cap.2.2.2.1
  have order := q.order
  have l := start.left
  have r := start.right
  apply start_ok 0 start.ready start.outer (by omega) (by omega) (by omega) (by omega)
  intro m lt t d b ready change₁ outer
  have inner := (change₁.off (q.n+2) (by omega) (by omega)).trans start.inner
  apply start_ok 5 ready inner (by omega) (by omega) (by omega) (by omega)
  intro n le w e z current change₂ idx
  have first := (change₂.off (q.n+4) (by omega) (by omega)).trans outer
  have arg := (change₂.off (q.n+3) (by omega) (by omega)).trans
    ((change₁.off _ (by omega) (by omega)).trans start.factor)
  exact body_ok parsed safe (Nat.lt_of_lt_of_le lt l) (Nat.lt_of_lt_of_le le r)
    current start.lo start.hi first idx arg

theorem Shape.correct (safe : q.Safe) : q.Correct := by
  intro p parsed oracle s a i j x bias start c fuel enough
  have ok := within (a := a) (oracle := oracle) (x := x) (c := c) safe start.lo start.hi start.left start.right
  exact ⟨schedule_bounds.1,schedule_bounds.2,ok,origin (checked parsed).2.1 ok start.ready.base.len,
    nested_ok parsed safe start enough⟩

end Makoto.S1.Woven
