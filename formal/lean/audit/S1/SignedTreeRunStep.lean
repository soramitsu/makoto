import SignedTreeRunRanges
import GridRunCountdown

/-! One visit to the innermost block, including preparation, allocation,
checked range aliases, transfer, writeback and both temporary owners. -/
namespace Makoto.S1.SignedTree
open Forest (State Roots Delta Action effect)
open Grid (Ready Complete)
open SplitMix (Values)

def Shape.attempt (q : Shape) (oracle : Heap.Oracle) : Action := fun s c => do
  let ((yes,t),next) ← Chain.runBox (Forest.allocPlan 3 q.dst) q.dst s oracle c
  if yes then return (← Chain.invoke q.plan (← q.checkRanges t),next)
  return (t,next)

def Shape.body (q : Shape) (act : Action) : Action := fun s c => do
  act (← q.prepare s) c

def Shape.gap (q : Shape) := q.dst - 3

variable {q : Shape} {s : Frame} {a : Roots} {p : Values} {x : Int}
  {cursor : Nat} {oracle : Heap.Oracle} {ns : Nat → Nat} {c : Nat → Int}

theorem Shape.owners (q : Shape) : q.sizes.length+q.gap = q.dst := by
  have := q.layout_bounds
  simp only [Shape.gap,Shape.sizes,List.length_cons,List.length_nil]
  omega

theorem attempt_ok (base : State q.sizes s a) (slots : Slots q s p)
    (arg : s 4 = some (.num .u8 x)) (small : Ty.u8.Fits x)
    (ord : p.call.Bounded 3) (fit : p.call.Fits q.sizes 0)
    (free : s q.dst = none ∧ s (q.dst+1) = none) :
    ∃ t, q.attempt oracle s cursor = some (t,cursor+1) ∧
      State q.sizes t (if oracle cursor then p.call.changed 0 x a else a) ∧
      Delta 3 (q.dst+2) (q.dst+8) s t := by
  have := q.layout_bounds
  have alloc := Forest.allocate (n := 3) (dst := q.dst) arg free oracle cursor
  cases grant : oracle cursor
  · exact ⟨s,by simp [Shape.attempt,alloc,grant],base,Delta.refl⟩
  let v := setSlot s (q.dst+1) (some (.box (.num .u8 x)))
  have store : State q.sizes v a := base.slot _ (show 3 ≤ q.dst+1 by omega)
  have fixed (j : Nat) (h : j ≠ q.dst+1) : v j = s j := slot_frame _ _ h
  obtain ⟨u,run,stored,checked,stable⟩ :=
    ranges_ok store (slots.keep fun j lt => fixed j (by omega)) ord fit
  have pack : u (q.dst+1) = some (.box (.num .u8 x)) :=
    (stable.off _ (by omega) (by omega)).trans (if_pos rfl)
  obtain ⟨t,_,_,call,_,_,_,_,_,_,state,keep,gone⟩ :=
    Forest.invoke_at stored checked pack (show 3 ≤ q.dst by omega) ord fit small
  rw [show p.call.arranged q.dst .compact = q.plan from rfl] at call
  refine ⟨t,?_,state,?_,?_⟩
  · unfold v at run
    simp [Shape.attempt,alloc,grant,run,call]
  · intro j high off
    by_cases owned : j = q.dst+1
    · subst j
      exact gone.trans free.2.symm
    exact (keep j high owned).trans ((stable.off j high off).trans (fixed j owned))
  intro j high
  by_cases owned : j = q.dst+1
  · subst j
    exact .inl (gone.trans free.2.symm)
  rw [keep j high owned,← fixed j owned]
  exact stable.scalar j high

theorem body_ok (b : q.Bounded) (safe : q.Safe) (cnt : q.Counts ns)
    (inp : q.Input c) (small : Ty.u8.Fits x) (ready : Ready q.sizes s a x q.gap)
    (args : Args q s c) (ctrs : Counters q s ns) :
    Complete q.sizes oracle x q.start 0 (fun _ => q.body (q.attempt oracle))
      [(0,(q.values ns c).call)] s cursor a q.gap := by
  have := q.layout_bounds
  have len : q.sizes.length = 3 := rfl
  have gap := q.owners
  obtain ⟨_,_,ord,fit⟩ := safe ns c cnt inp
  obtain ⟨u,done,d,slots⟩ := run_ok b safe cnt inp args ctrs
  have state : State q.sizes u a := ready.base.agree fun r lt => d.off _ (Nat.zero_le _) (by omega)
  have d' : Delta q.sizes.length q.start q.dst s u :=
    ⟨fun j _ h => d.off j (Nat.zero_le _) h,fun j _ => d.scalar j (Nat.zero_le _)⟩
  have now := ready.transfer state d' (by omega) (by intros; omega)
  obtain ⟨t,run,result,tail⟩ := attempt_ok (oracle := oracle) (cursor := cursor) state
    slots now.arg small ord fit (now.free q.dst (.inl gap.symm))
  refine ⟨t,?_,?_,(d'.widen (by omega) (by omega)).trans (tail.widen (by omega) (by omega))⟩
  · intro fuel _
    simp [Shape.body,done,run]
  simp only [effect]
  exact now.transfer result tail (by omega) (by intros; omega)

end Makoto.S1.SignedTree
