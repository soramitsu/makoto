import DualMixRanges
import DualSliceRun

/-! A grant consumes one box and copies the shared first byte to root
zero, then the payload to root two. A refusal skips all three range
checks. Both paths consume exactly one entry from the oracle. -/
namespace Makoto.S1.DualMix
open Forest (State Roots Delta)
set_option maxHeartbeats 1800000

def attempt (oracle : Heap.Oracle) (s : Frame) (c : Nat) : Option (Frame × Nat) := do
  let ((yes,t),next) ← Chain.runBox (Forest.allocPlan 3 16) 16 s oracle c
  if yes then return (← Chain.invoke ((windows 0 0).plan 16) (← ranges t),next)
  return (t,next)

def run (oracle : Heap.Oracle) (s : Frame) (c : Nat) : Option (Frame × Nat) := do
  let t ← (DualSlice.calculate 3 5 s).toOption
  attempt oracle t c

def changed (yes : Bool) (l : Nat) (x : Int) (a : Roots) : Roots :=
  if yes then fun r =>
    if r = 0 then (a 0).set l ((a 1)[l]?.getD .unit)
    else if r = 2 then (a 2).set l (.num .u8 x)
    else a r
  else a

def FrameOK (s t : Frame) :=
  t 16 = none ∧ t 17 = none ∧ Delta 3 10 30 s t

variable {q : Shape} {n l h : Nat} {s : Frame} {a : Roots} {x : Int}

private theorem changed_eq :
    (windows l h).changed 0 x a = changed true l x a := by
  funext r
  simp only [changed,Forest.Call.changed,if_true,windows,Nat.zero_add]
  split
  · subst r; rfl
  split
  · subst r; rfl
  rfl

theorem attempt_ok (oracle : Heap.Oracle) (c : Nat) (base : State [n,n,n] s a)
    (small : n ≤ 65535) (ord : l < h) (bound : h ≤ n)
    (lo : s 14 = some (.num .usize l)) (hi : s 15 = some (.num .usize h))
    (byte : s 4 = some (.num .u8 x)) (ok : Ty.u8.Fits x)
    (free : s 16 = none ∧ s 17 = none) :
    ∃ t, attempt oracle s c = some (t,c+1) ∧
      State [n,n,n] t (changed (oracle c) l x a) ∧ FrameOK s t := by
  have alloc := Forest.allocate (n := 3) (dst := 16) byte free oracle c
  cases grant : oracle c
  · exact ⟨s,by simp [attempt,alloc,grant],base,free.1,free.2,Delta.refl⟩
  let v := setSlot s 17 (some (.box (.num .u8 x)))
  have stored : State [n,n,n] v a := base.slot _ (by simp)
  obtain ⟨u,done,ready,checked,off⟩ :=
    ranges_ok (l := l) (h := h) stored small ord bound lo hi
  have pack : u 17 = some (.box (.num .u8 x)) :=
    (off.off 17 (by decide) (by decide)).trans (if_pos rfl)
  have limits : (windows l h).Bounded 3 := by
    simp only [windows,Forest.Call.Bounded,Forest.Arg.Bounded]
    omega
  have fits : (windows l h).Fits [n,n,n] 0 := by
    simp [windows,Forest.Call.Fits,Forest.Arg.Fits,Forest.size,ord,bound]
  obtain ⟨t,_,_,call,_,_,_,_,_,_,state,same,gone⟩ :=
    Forest.invoke_ok ready checked pack (by simp) limits fits ok
  have keep (j : Nat) (far : 3 ≤ j) (out : j < 17 ∨ 30 ≤ j) : t j = s j :=
    (same j far (by omega)).trans ((off.off j far (by omega)).trans (slot_frame _ _ (by omega)))
  have cleanup : Delta 3 10 30 s t := by
    refine ⟨fun j far h => keep j far (by omega),?_⟩
    intro j far
    by_cases allocSlot : j = 17
    · subst j
      exact .inl (gone.trans free.2.symm)
    rw [same j far allocSlot]
    rcases off.scalar j far with eq | scalar
    · exact .inl (eq.trans (slot_frame _ _ allocSlot))
    exact .inr scalar
  rw [changed_eq] at state
  refine ⟨t,?_,state,(keep 16 (by decide) (by decide)).trans free.1,gone,cleanup⟩
  change Chain.invoke ((windows 0 0).plan 16) u = some t at call
  unfold v at done
  simp [attempt,alloc,grant,done,call]

def Shape.Correct (q : Shape) :=
  ∀ start i j finish k d, q.domain.Input start i j finish k d →
    ∀ oracle : Heap.Oracle, ∀ c s a x,
    State [q.n,q.n,q.n] s a → DualSlice.input 3 5 s start i j finish k d →
    s 4 = some (.num .u8 x) → Ty.u8.Fits x → s 16 = none ∧ s 17 = none →
    ∃ t, run oracle s c = some (t,c+1) ∧
      State [q.n,q.n,q.n] t (changed (oracle c) (start+i*j).toNat x a) ∧ FrameOK s t

theorem Shape.correct (bound : q.Bounded) (safe : q.Safe) : q.Correct := by
  intro start i j finish k d pre oracle c s a x base args byte ok free
  have fit := safe.2 _ _ _ _ _ _ pre
  have small : q.n ≤ 65535 := bound.1
  obtain ⟨v,calculated,ends⟩ :=
    DualSlice.calculate_ok (n := q.n) fit args (by decide) small
  obtain ⟨_,_,_,_,pos,ord,upper⟩ := fit
  change finish + k*d ≤ (q.n : Int) at upper
  have state : State [q.n,q.n,q.n] v a :=
    base.agree fun i lt => ends.stores.off i (Nat.zero_le _) (by simp at lt; omega)
  obtain ⟨t,done,out,empty,gone,keep⟩ := attempt_ok (l := (start+i*j).toNat)
    (h := (finish+k*d).toNat) oracle c state small (by omega) (by omega) ends.first ends.last
    ((ends.stores.off 4 (Nat.zero_le _) (by decide)).trans byte) ok
    ⟨(ends.stores.off 16 (Nat.zero_le _) (by decide)).trans free.1,
      (ends.stores.off 17 (Nat.zero_le _) (by decide)).trans free.2⟩
  have frame : Delta 3 10 30 s v :=
    ⟨fun j _ h => ends.stores.off j (Nat.zero_le _) (by omega),
      fun j _ => ends.stores.scalar j (Nat.zero_le _)⟩
  exact ⟨t,by simp [run,calculated,Except.toOption,done],out,empty,gone,frame.trans keep⟩

end Makoto.S1.DualMix
