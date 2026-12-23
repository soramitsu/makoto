import ScatterMixDecode
import ScatterMixOrigin

/-! Check each range on the granting arm, then replay the two actual
plans collected from the decoded caller. A refusal touches no roots. -/
namespace Makoto.S1.ScatterMix
open Forest (Roots State callSites binding allocPlan)

def ranges (q : Shape) : Nat → Frame → Option Frame
  | 0,s => some s
  | j+1,s => do
    let t ← ranges q j s
    Chain.checkRange (j+2) (q.idx j) (slots q.dst j) (q.root j) (q.stop j) t

def indices (q : Shape) (s : Frame) (k : Nat → Nat) :=
  ∀ j < q.n, s (q.idx j) = some (.num .usize (k j))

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
    return (← WideMix.invoke p call checked,next)
  return (v,next)

def CorrectRun (q : Shape)
    (run : Heap.Oracle → Frame → Nat → Option (Frame × Nat)) :=
  ∀ (oracle : Heap.Oracle) (s : Frame) (cursor : Nat) (a : Roots) (k : Nat → Nat) (x : Int),
    State q.sizes s a → indices q s k → s (q.u+1) = some (.num .u8 x) →
    Ty.u8.Fits x → q.Input k → (∀ i ≥ q.dst, s i = none) →
    let b := output q.n q.root k (oracle cursor) a x
    ∃ t, run oracle s cursor = some (t,cursor+1) ∧ State q.sizes t b ∧
      Origin q.n q.root k (oracle cursor) a x b ∧ t q.dst = none ∧ t (q.dst+1) = none ∧
      (∀ i ≥ q.m, i < q.dst → t i = s i) ∧
      (∀ i ≥ q.dst, t i = none ∨ ∃ v : Scalar, t i = some (.scalar v)) ∧
      (oracle cursor = false → t = s)

def Shape.Correct (q : Shape) :=
  ∀ p, interpret p = some q → CorrectRun q (replay p)

variable {q : Shape} {p : Schema.Program} {a : Roots} {k : Nat → Nat} {s : Frame} {m : Nat}

theorem ranges_ok (b : q.Bounded) (ok : Layout q.n q.root q.dst k q.stop q.sizes)
    (base : State q.sizes s a) (idx : indices q s k) (count : m ≤ q.n) :
    ∃ t, ranges q m s = some t ∧ CheckedAt q.dst t k q.stop m ∧
      ∀ i, i < q.dst+2 ∨ slots q.dst m ≤ i → t i = s i := by
  induction m with
  | zero => exact ⟨s,rfl,fun _ h => False.elim (by omega),fun _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨t,prior,ends,off⟩ := ih (by omega)
    obtain ⟨l,h⟩ := ok.room j count
    have bound := ok.bound j count
    have cursor := (off _ (.inl (show q.idx j < q.dst+2 by
      unfold Shape.idx Shape.dst Shape.u; omega))).trans (idx _ count)
    have := ok.fresh
    have root := (off _ (.inl (show q.root j < q.dst+2 by omega))).trans (base.root _ bound)
    obtain ⟨u,run,now,keep⟩ := Chain.check_ok (j+2) (slots q.dst j) cursor root
      ((base.typed _ bound).live .read) (Nat.le_of_lt l) (by rw [base.len _ bound]; exact h)
      (b.2.2 _ (List.mem_range.mpr count)).2.2.2
    refine ⟨u,?_,?_,?_⟩
    · rw [ranges,prior]
      exact run
    · intro i lt
      by_cases eq : i = j
      · subst i
        exact now
      exact (ends i (by omega)).agree
        (keep _ (.inl (by unfold slots; omega))) (keep _ (.inl (by unfold slots; omega)))
    intro i far
    unfold slots at far keep off
    exact (keep _ (by omega)).trans (off _ (by omega))

set_option maxHeartbeats 1200000 in
theorem Shape.correct (ok : q.Safe) : q.Correct := by
  intro p parsed oracle s cursor a k x base index byte small input free
  obtain ⟨bound,link,body⟩ := checked parsed
  have layout := Shape.layout bound ok input
  have fresh := layout.fresh
  unfold Connected plans at link
  obtain ⟨alloc,rest,sites,first,tail⟩ := List.map_eq_cons_iff.mp link
  obtain ⟨helper,last,second⟩ := List.map_eq_singleton_iff.mp tail
  obtain ⟨_,ba⟩ := Prod.mk.inj first
  obtain ⟨_,bh⟩ := Prod.mk.inj second
  have call := Forest.ordinary_binding bh (by change (5 : Nat) ≠ 8; decide)
  have grant := Forest.allocate (dst := q.dst) byte ⟨free _ (by omega),free _ (by omega)⟩ oracle cursor
  have target : (allocPlan q.u q.dst).dst = some q.dst := rfl
  simp only [replay,decoded_ranges parsed]
  simp only [sites,last,ba,target,grant,call,Bind.bind,Option.bind]
  have src := origin layout base (oracle cursor) x
  cases draw : oracle cursor with
  | false =>
    rw [draw] at src
    refine ⟨s,rfl,base,src,free _ (by omega),free _ (by omega),fun _ _ _ => rfl,?_,fun _ => rfl⟩
    exact fun i h => .inl (free i h)
  | true =>
    rw [draw] at src
    let u := setSlot s (q.dst+1) (some (.box (.num .u8 x)))
    have state : State q.sizes u a := base.slot _ (by omega)
    have idx : indices q u k := fun j lt =>
      (slot_frame _ _ (by unfold Shape.idx Shape.dst Shape.u; omega)).trans (index _ lt)
    obtain ⟨r,checked,ends,off⟩ := ranges_ok bound layout state idx (Nat.le_refl _)
    have rooted : State q.sizes r a := state.agree fun _ _ => off _ (.inl (by omega))
    have box : r (q.dst+1) = some (.box (.num .u8 x)) :=
      (off _ (.inl (by omega))).trans (if_pos rfl)
    obtain ⟨t,ran,final,frame⟩ := invoke_ok body layout rooted ends box small
    have same (i : Nat) (early : q.sizes.length ≤ i) (low : i < q.dst+1) : t i = s i := by
      rw [frame _ early,if_neg (by omega),off _ (.inl (by omega))]
      exact slot_frame _ _ (by omega)
    refine ⟨t,?_,final,src,(same _ fresh (by omega)).trans (free _ (by omega)),
      (frame _ (by omega)).trans (if_pos rfl),fun _ early low => same _ early (by omega),?_,by simp⟩
    · dsimp only [u] at checked
      simp only [if_true,checked,ran]
      rfl
    intro i far
    rw [frame _ (by omega)]
    by_cases moved : i = q.dst+1
    · exact .inl (if_pos moved)
    rw [if_neg moved]
    by_cases inRange : q.dst+2 ≤ i ∧ i < slots q.dst q.n
    · exact .inr (checked_slot ends inRange.1 inRange.2)
    exact .inl ((off _ (by omega)).trans ((slot_frame _ _ moved).trans (free _ far)))

end Makoto.S1.ScatterMix
