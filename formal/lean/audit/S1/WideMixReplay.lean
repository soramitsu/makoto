import WideMixRun

/-! The replay consumes the two calls collected from Core, including
their real modes, roots, operand slots and bindings. It checks the
ranges only when allocation succeeds. -/
namespace Makoto.S1.WideMix
open Forest (Roots State Bytes size callSites binding allocPlan)

def replay (p : Schema.Program) (oracle : Heap.Oracle) (s : Frame) (cursor : Nat) :
    Option (Frame × Nat) := do
  let q ← (p.fns[6]?).bind caller
  let [alloc,helper] := callSites p | none
  let first ← binding p alloc
  let dst ← first.dst
  let ((grant,v),next) ← Chain.runBox first dst s oracle cursor
  if grant then
    let checked ← ranges q q.n v
    let call ← Mixed.atCall p helper
    return (← invoke p call checked,next)
  return (v,next)

def output (grant : Bool) (a : Roots) (k : Nat) (x : Int) : Roots :=
  if grant then changed a k x (donor a k) else a

def Origin (grant : Bool) (a : Roots) (k : Nat) (x : Int) (final : Roots) (n : Nat) :=
  ∀ j < n, ∀ i, (final j)[i]? = if grant ∧ i = k ∧ j ≠ 0 then
    if j = 1 then some (.num .u8 x) else (a 0)[k]? else (a j)[i]?

def CorrectRun (q : Shape)
    (run : Heap.Oracle → Frame → Nat → Option (Frame × Nat)) :=
  ∀ (oracle : Heap.Oracle) (s : Frame) (cursor : Nat) (a : Roots) (k : Nat) (x : Int),
    State q.sizes s a → s q.n = some (.num .usize k) → s (q.n+1) = some (.num .u8 x) →
    Ty.u8.Fits x → k ≤ q.limit → (∀ i ≥ q.n+2, s i = none) →
    let b := output (oracle cursor) a k x
    ∃ t, run oracle s cursor = some (t,cursor+1) ∧ State q.sizes t b ∧
      Origin (oracle cursor) a k x b q.n ∧ t (q.n+2) = none ∧ t (q.n+3) = none ∧
      t q.n = s q.n ∧ t (q.n+1) = s (q.n+1) ∧
      (∀ i ≥ q.n+2, t i = none ∨ ∃ v : Scalar, t i = some (.scalar v)) ∧
      (oracle cursor = false → t = s)

def Shape.Correct (q : Shape) :=
  ∀ p, interpret p = some q → CorrectRun q (replay p)

variable {q : Shape} {p : Schema.Program} {a : Roots} {k : Nat} {s : Frame}

theorem origin (b : q.Bounded) (ok : q.Safe) (le : k ≤ q.limit)
    (base : State q.sizes s a) (grant : Bool) (x : Int) :
    Origin grant a k x (output grant a k x) q.n := by
  intro j lt i
  have read := (donor_ok b ok le base).2.1
  have room := Shape.room ok le lt
  rw [← base.len j lt] at room
  have fits : k < (a j).length := by omega
  cases grant
  · simp [output]
  by_cases shared : j = 0
  · simp [output,changed,shared]
  by_cases hit : i = k
  · subst i
    simp [output,changed,shared,stored,fits,read,apply_ite some]
  simp [output,changed,shared,hit,List.getElem?_set_ne (Ne.symm hit)]

set_option maxHeartbeats 1200000 in
theorem Shape.correct (ok : q.Safe) : q.Correct := by
  intro p parsed oracle s cursor a k x base index byte small le free
  obtain ⟨bound,link,_⟩ := checked parsed
  unfold Connected plans at link
  obtain ⟨alloc,rest,sites,first,tail⟩ := List.map_eq_cons_iff.mp link
  obtain ⟨helper,last,second⟩ := List.map_eq_singleton_iff.mp tail
  obtain ⟨_,ba⟩ := Prod.mk.inj first
  obtain ⟨_,bh⟩ := Prod.mk.inj second
  have call := Forest.ordinary_binding bh (by change (5 : Nat) ≠ 8; decide)
  have grant := Forest.allocate (dst := q.n+2) byte ⟨free _ (by omega),free _ (by omega)⟩ oracle cursor
  have target : (allocPlan q.n (q.n+2)).dst = some (q.n+2) := rfl
  simp only [replay,decoded_ranges parsed]
  simp only [sites,last,ba,target,grant,call,Bind.bind,Option.bind]
  have src := origin bound ok le base (oracle cursor) x
  cases draw : oracle cursor with
  | false =>
    rw [draw] at src
    refine ⟨s,rfl,base,src,free _ (by omega),free _ (by omega),rfl,rfl,?_,fun _ => rfl⟩
    exact fun i h => .inl (free i h)
  | true =>
    rw [draw] at src
    let u := setSlot s (q.n+3) (some (.box (.num .u8 x)))
    have state : State q.sizes u a := base.slot _ (by unfold n; omega)
    have idx : u q.n = some (.num .usize k) := (slot_frame _ _ (by omega)).trans index
    obtain ⟨r,checked,ends,off⟩ := ranges_ok bound ok state idx le (Nat.le_refl _)
    have rooted : State q.sizes r a :=
      state.agree fun _ _ => off _ (.inl (by unfold n; omega))
    have box : r (q.n+3) = some (.box (.num .u8 x)) :=
      (off _ (.inl (by omega))).trans (if_pos rfl)
    obtain ⟨t,ran,final,frame⟩ := invoke_ok parsed ok le rooted ends box small
    have same (i : Nat) (early : q.n ≤ i) (low : i < q.n+3) : t i = s i := by
      rw [frame _ early,if_neg (by omega),off _ (.inl (by omega))]
      exact slot_frame _ _ (by omega)
    refine ⟨t,?_,final,src,(same _ (by omega) (by omega)).trans (free _ (by omega)),
      (frame _ (by omega)).trans (if_pos rfl),same _ (by omega) (by omega),
      same _ (by omega) (by omega),?_,by simp⟩
    · dsimp only [u] at checked
      simp only [if_true,checked,ran]
      rfl
    intro i far
    rw [frame _ (by omega)]
    by_cases moved : i = q.n+3
    · exact .inl (if_pos moved)
    rw [if_neg moved]
    by_cases inRange : q.n+4 ≤ i ∧ i < slots q.n q.n
    · exact .inr (checked_slot ends inRange.1 inRange.2)
    exact .inl ((off _ (by omega)).trans ((slot_frame _ _ moved).trans (free _ far)))

end Makoto.S1.WideMix
