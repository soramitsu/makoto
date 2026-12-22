import SplitMixRanges

/-! One inner iteration computes its new base even if allocation
fails. A successful call consumes the freshly allocated box before
returning to the countdown. -/
namespace Makoto.S1.SplitMix
open Forest (Roots State Delta Action effect)
open Grid (Ready Complete)
open SignedSlice (atU)
set_option maxHeartbeats 1800000

def attempt (oracle : Heap.Oracle) : Action := fun s c => do
  let ((yes,t),next) ← Chain.runBox (Forest.allocPlan 3 25) 25 s oracle c
  if yes then return (← Chain.invoke plan (← ranges t),next)
  return (t,next)

def body (act : Action) : Action := fun s c => do
  let t ← (execute ⟨6,16⟩ s (.bind 24 (.binary .add (.copy 18) (.copy 21)))).toOption
  act t c

variable {q : Shape} {p : Values} {s : Frame} {a : Roots} {x : Int}
  {i j k c : Nat} {oracle : Heap.Oracle}

theorem values_fit (b : q.Bounded) (safe : q.Safe) (input : q.Input p)
    (left : i < q.u) (right : j < q.v) :
    p.call.Bounded 3 ∧ p.call.Fits q.sizes (i+j) := by
  obtain ⟨one,two,three⟩ := windows safe input left right
  obtain ⟨n0,n1,n2,_⟩ := b
  simp only [Window] at one two three
  simp [Values.call,Forest.Call.Bounded,Forest.Arg.Bounded,Forest.Call.Fits,Forest.Arg.Fits,
    Shape.sizes,Forest.size]
  omega

theorem attempt_ok (b : q.Bounded) (base : State q.sizes s a)
    (ps : Offsets p s) (slot : s 24 = some (.num .usize k))
    (arg : s 4 = some (.num .u8 x)) (small : Ty.u8.Fits x)
    (ord : p.call.Bounded 3) (fit : p.call.Fits q.sizes k)
    (free : s 25 = none ∧ s 26 = none) :
    ∃ t, attempt oracle s c = some (t,c+1) ∧
      State q.sizes t (if oracle c then p.call.changed k x a else a) ∧
      Delta 3 27 39 s t := by
  have alloc := Forest.allocate (n := 3) (dst := 25) arg free oracle c
  cases grant : oracle c
  · exact ⟨s,by simp [attempt,alloc,grant],base,Delta.refl⟩
  let v := setSlot s 26 (some (.box (.num .u8 x)))
  have store : State q.sizes v a := base.slot _ (show 3 ≤ 26 by decide)
  have fixed (j : Nat) (h : j ≠ 26) : v j = s j := slot_frame _ _ h
  have current : Offsets p v := fun j lt => (fixed _ (by omega)).trans (ps j lt)
  obtain ⟨u,run,stored,checked,stable⟩ := ranges_ok store b fit
    ((fixed _ (by decide)).trans slot) current
  have pack : u 26 = some (.box (.num .u8 x)) :=
    (stable.off _ (by decide) (by decide)).trans (if_pos rfl)
  obtain ⟨t,_,_,call,_,_,_,_,_,_,state,keep,gone⟩ :=
    Forest.invoke_ok stored checked pack (by simp [Shape.sizes]) ord fit small
  change Chain.invoke plan u = some t at call
  refine ⟨t,?_,state,?_,?_⟩
  · unfold v at run
    simp [attempt,alloc,grant,run,call]
  · intro j high off
    by_cases owned : j = 26
    · subst j
      exact gone.trans free.2.symm
    exact (keep j high owned).trans ((stable.off j high off).trans (fixed j owned))
  intro j high
  by_cases owned : j = 26
  · subst j
    exact .inl (gone.trans free.2.symm)
  rw [keep j high owned,← fixed j owned]
  exact stable.scalar j high

def visit (p : Values) (i : Nat) : Grid.Visit := fun j _ _ => [(i+j,p.call)]

theorem body_ok (b : q.Bounded) (safe : q.Safe) (input : q.Input p) (small : Ty.u8.Fits x)
    (left : i < q.u) (right : j < q.v) (ready : Ready q.sizes s a x 22)
    (ps : Offsets p s) (outer : s 18 = some (.num .usize i))
    (inner : s 21 = some (.num .usize j)) :
    Complete q.sizes oracle x 24 0 (fun _ => body (attempt oracle)) (visit p i j c a)
      s c a 22 := by
  have fit := (windows safe input left right).1.base_word b.1
  unfold Projection.Word at fit
  have done := add_ok 16 24 outer inner (by omega)
  let v := atU s 24 (i+j)
  have stored : State q.sizes v a := ready.base.slot _ (show 3 ≤ 24 by decide)
  have d : Delta 3 24 25 s v := Delta.slot s _ (by decide) (by decide)
  have current := ready.transfer stored d (by simp [Shape.sizes]) (by simp [Shape.sizes])
  obtain ⟨ord,win⟩ := values_fit b safe input left right
  obtain ⟨t,run,state,tail⟩ := attempt_ok (k := i+j) (oracle := oracle) (c := c) b stored
    (ps.keep d (by decide)) rfl current.arg small ord win (current.free 25 (.inl rfl))
  refine ⟨t,?_,?_,(d.widen (by decide) (by simp [Shape.sizes])).trans (tail.widen (by decide) (by simp [Shape.sizes]))⟩
  · intro fuel enough
    unfold v at run
    simp [body,done,Except.toOption,visit,run]
  simp only [visit,effect]
  exact current.transfer state tail (by simp [Shape.sizes]) (by simp [Shape.sizes])

end Makoto.S1.SplitMix
