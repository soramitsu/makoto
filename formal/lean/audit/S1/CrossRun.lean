import CrossCall
import CrossLocal

/-! Frame semantics for a mixed call inside a guard, a countdown loop
or a recursive function. The oracle gives the allocation outcome at each
counter. A reached counter occurs once, so distinct attempts are free to
succeed or fail independently. Fuel counts loop tests or recursive entries. -/
namespace Makoto.S1.Cross

abbrev Grants := Nat → Bool

def Shape.atIndex (q : Shape) (grants : Grants) (site src dst : Nat) (s : Frame) : Option Frame :=
  do q.step site src dst s (grants (← index s src))

def Shape.guarded (q : Shape) (grants : Grants) (limit : Nat) (s : Frame) : Option Frame := do
  let t ← (execute ⟨6,0⟩ s (.bind 3 (.binary .lt (.copy 1) (.const (.num .usize limit))))).toOption
  if ← (Dynamic.flagAt 1 t 3).toOption then q.atIndex grants 2 1 4 t else return t

def Shape.rounds (q : Shape) (grants : Grants) (delta : Nat) : Nat → Frame → Option Frame
  | 0,_ => none
  | fuel+1,s => do
    let t ← (execute ⟨6,2⟩ s (.bind 4 (.binary .gt (.copy 3) (.const (.num .usize 0))))).toOption
    if ← (Dynamic.flagAt 1 t 4).toOption then
      let u ← (execute ⟨6,3⟩ t
        (.bind 5 (.binary .sub (.copy 3) (.const (.num .usize delta))))).toOption
      let v ← (execute ⟨6,4⟩ u (.assign ⟨3,[]⟩ (.copy 5))).toOption
      q.rounds grants delta fuel (← q.atIndex grants 5 3 6 v)
    else return t

def Shape.descent (q : Shape) (grants : Grants) (delta : Nat) : Nat → Frame → Option Frame
  | 0,_ => none
  | fuel+1,s => do
    let t ← (execute ⟨6,0⟩ s (.bind 3 (.binary .gt (.copy 1) (.const (.num .usize 0))))).toOption
    if ← (Dynamic.flagAt 1 t 3).toOption then
      let u ← (execute ⟨6,2⟩ t
        (.bind 4 (.binary .sub (.copy 1) (.const (.num .usize delta))))).toOption
      let v ← q.atIndex grants 3 4 5 u
      let (saved,input) ← Mixed.prepare v recPlan
      let out ← q.descent grants delta fuel input
      Mixed.finish recPlan saved out .unit
    else return t

def Shape.run (q : Shape) (grants : Grants) (s : Frame) (fuel : Nat) : Option Frame :=
  match q.form with
  | .branch limit => q.guarded grants limit s
  | .loop _ _ d => do
    let t ← (execute ⟨6,0⟩ s (.bind 3 (.use (.copy 1)))).toOption
    q.rounds grants d fuel t
  | .recur _ d => q.descent grants d fuel s

def Shape.sweep (q : Shape) (grants : Grants) (x : Int) : Nat → List Value → List Value
  | 0,xs => xs
  | k+1,xs => q.sweep grants x k (q.changed xs k x (grants k))

def Shape.output (q : Shape) (grants : Grants) (x : Int) (i : Nat) (xs : List Value) :=
  match q.form with
  | .branch limit => if i < limit then q.changed xs i x (grants i) else xs
  | _ => q.sweep grants x i xs

def start : Dynamic.Form → Nat
  | .branch .. => 4
  | .loop .. => 6
  | .recur .. => 5

def requires (i : Nat) : Dynamic.Form → Prop
  | .branch .. => True
  | .loop limit .. | .recur limit .. => i ≤ limit

def Shape.Free (q : Shape) (dst : Nat) (s : Frame) :=
  q.boxed = true → s dst = none ∧ s (dst+1) = none

structure Stable (q : Shape) (dst : Nat) (s t : Frame) : Prop where
  idx : t 1 = s 1
  byte : t 2 = s 2
  outside : ∀ j, dst + (if q.boxed then 8 else 6) ≤ j → t j = s j
  free : q.Free dst t

structure Cells (q : Shape) (xs : List Value) : Prop where
  size : xs.length = q.n
  live : ∀ a ∈ xs, a.allowed .read = true
  copy : ∀ a ∈ xs, a.allowed .copy = true

def Complete (q : Shape) (dst : Nat) (s : Frame) (i : Nat)
    (run : Nat → Option Frame) (ys : List Value) :=
  ∃ t, (∀ fuel, i < fuel → run fuel = some t) ∧ t 0 = some (.array ys) ∧ Stable q dst s t

variable {q : Shape} {s t u : Frame} {xs : List Value}
    {i k dst : Nat} {x : Int} {grants : Grants}

theorem Cells.changed (ok : Cells q xs) {grant : Bool} : Cells q (q.changed xs k x grant) :=
  ⟨(q.changed_length ..).trans ok.size,Shape.changed_live ok.live,Shape.changed_copyable ok.copy⟩

theorem Cells.sweep (ok : Cells q xs) : Cells q (q.sweep grants x k xs) := by
  induction k generalizing xs with
  | zero => exact ok
  | succ k ih => exact ih ok.changed

theorem Cells.output (ok : Cells q xs) : Cells q (q.output grants x i xs) := by
  unfold Shape.output
  split
  · split
    · exact ok.changed
    · exact ok
  · exact ok.sweep

theorem Stable.trans (a : Stable q dst s t) (b : Stable q dst t u) : Stable q dst s u :=
  ⟨b.idx.trans a.idx,b.byte.trans a.byte,fun j off => (b.outside j off).trans (a.outside j off),b.free⟩

theorem Shape.Free.localSlot (free : q.Free dst s) {j : Nat} (v : Value)
    (lo : 2 < j) (hi : j < dst) : Stable q dst s (setSlot s j (some v)) := by
  refine ⟨slot_frame _ _ (by omega),slot_frame _ _ (by omega),fun _ bound =>
    slot_frame _ _ (by omega),?_⟩
  intro box
  exact ⟨(slot_frame _ _ (by omega)).trans (free box).1,
    (slot_frame _ _ (by omega)).trans (free box).2⟩

theorem Shape.Free.rootSlot (free : q.Free dst s) (value : Value) (lo : 2 < dst) :
    Stable q dst s (setSlot s 0 (some value)) := by
  refine ⟨rfl,rfl,fun _ bound => slot_frame _ _ (by omega),?_⟩
  intro box
  exact ⟨(slot_frame _ _ (by omega)).trans (free box).1,
    (slot_frame _ _ (by omega)).trans (free box).2⟩

end Makoto.S1.Cross
