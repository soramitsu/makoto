import WovenDecode
import WovenValid
import GridRunCountdown

/-! Each attempt reads its own computed lower bound. Range checks
follow the option switch, so refusal consumes one oracle event and
leaves both owner slots free. -/
namespace Makoto.S1.Woven
open Forest (State Roots Action Delta)
open ScatterMix (slots CheckedAt)

def ranges (q : Shape) (site dst src : Nat) : Nat → Frame → Option Frame
  | 0,s => some s
  | j+1,s => do
    let t ← ranges q site dst src j s
    Chain.checkRange (site+2+j) src (slots dst j) j (q.stop j) t

def attempt (q : Shape) (p : Schema.Program) (oracle : Heap.Oracle) (site dst src : Nat)
    (alloc call : Mixed.Plan) : Action := fun s c => do
  let ((grant,v),next) ← Chain.runBox alloc dst s oracle c
  if grant then
    let t ← ranges q site dst src q.n v
    return (← WideMix.invoke p call t,next)
  return (v,next)

def change (q : Shape) (a : Roots) (k : Nat) (x : Int) :=
  ScatterMix.effect id (fun _ => k) x (WideMix.donor a k) (List.range q.n) a

variable {q : Shape} {s : Frame} {a : Roots} {dst src m j cursor : Nat} {k x : Int}
  {p : Schema.Program} {oracle : Heap.Oracle}

theorem Room.bound (room : Room q k) (lt : j < q.n) :
    k.toNat < q.stop j ∧ q.stop j ≤ Forest.size q.sizes j := by
  have := room.fits _ lt
  have := room.nonneg
  omega

theorem ranges_ok (site : Nat) (b : q.Bounded) (room : Room q k)
    (fresh : q.n ≤ dst) (early : src < dst) (base : State q.sizes s a)
    (idx : s src = some (.num .usize k.toNat)) (le : m ≤ q.n) :
    ∃ t, ranges q site dst src m s = some t ∧ CheckedAt dst t (fun _ => k.toNat) q.stop m ∧
      ∀ i, i < dst+2 ∨ slots dst m ≤ i → t i = s i := by
  induction m with
  | zero => exact ⟨s,rfl,fun _ h => False.elim (by omega),fun _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨t,prev,ends,off⟩ := ih (by omega)
    obtain ⟨lo,hi⟩ := room.bound le
    have index := (off _ (.inl (show src < dst+2 by omega))).trans idx
    have root := (off _ (.inl (show j < dst+2 by omega))).trans (base.root _ le)
    obtain ⟨u,run,now,keep⟩ := Chain.check_ok (site+2+j) (slots dst j) index root
      ((base.typed _ le).live .read) (Nat.le_of_lt lo) (by rw [base.len _ le]; exact hi)
      (Shape.small b j)
    refine ⟨u,?_,?_,?_⟩
    · rw [ranges,prev]; exact run
    · intro i lt
      by_cases eq : i = j
      · subst i; exact now
      exact (ends i (by omega)).agree
        (keep _ (.inl (by unfold slots; omega))) (keep _ (.inl (by unfold slots; omega)))
    intro i far
    unfold slots at far keep off
    exact (keep _ (by omega)).trans (off _ (by omega))

theorem attempt_ok (site : Nat) (parsed : interpret p = some q) (room : Room q k)
    (fresh : q.n ≤ dst) (early : src < dst) (base : State q.sizes s a)
    (idx : s src = some (.num .usize k.toNat))
    (arg : s (q.n+1) = some (.num .u8 x)) (small : Ty.u8.Fits x)
    (free : s dst = none ∧ s (dst+1) = none) :
    ∃ t, attempt q p oracle site dst src (Forest.allocPlan q.n dst)
        (ScatterMix.plan q.n id dst) s cursor = some (t,cursor+1) ∧
      State q.sizes t (if oracle cursor then change q a k.toNat x else a) ∧
      Delta q.n (dst+2) (slots dst q.n) s t := by
  obtain ⟨b,_,body⟩ := (checked parsed).2
  have alloc := Forest.allocate arg free oracle cursor
  cases draw : oracle cursor
  · exact ⟨s,by simp [attempt,alloc,draw],base,Delta.refl⟩
  let u := setSlot s (dst+1) (some (.box (.num .u8 x)))
  have state : State q.sizes u a := base.slot _ (by unfold Shape.n at fresh; omega)
  have index : u src = some (.num .usize k.toNat) := (slot_frame _ _ (by omega)).trans idx
  obtain ⟨r,run,ends,off⟩ := ranges_ok site b room fresh early state index (Nat.le_refl _)
  have rooted : State q.sizes r a :=
    state.agree fun _ _ => off _ (.inl (by unfold Shape.n at fresh; omega))
  have box : r (dst+1) = some (.box (.num .u8 x)) := (off _ (.inl (by omega))).trans (if_pos rfl)
  have layout : ScatterMix.Layout q.n id dst (fun _ => k.toNat) q.stop q.sizes :=
    ⟨b.1,fresh,fun _ h => h,fun _ h => room.bound h,fun _ _ _ _ ne eq => False.elim (ne eq)⟩
  obtain ⟨t,call,final,keep⟩ := ScatterMix.invoke_ok body layout rooted ends box small
  have same (i : Nat) (lt : q.n ≤ i) (out : i < dst+2 ∨ slots dst q.n ≤ i) : t i = s i := by
    rw [keep i lt]
    split
    · subst i; exact free.2.symm
    exact (off _ out).trans (slot_frame _ _ (by assumption))
  refine ⟨t,?_,final,same,?_⟩
  · unfold u at run
    simp [attempt,alloc,draw,run,call]
  intro i hi
  by_cases between : dst+2 ≤ i ∧ i < slots dst q.n
  · rw [keep _ hi,if_neg (by omega)]
    exact .inr (ScatterMix.checked_slot ends between.1 between.2)
  exact .inl (same i hi (by omega))

end Makoto.S1.Woven
