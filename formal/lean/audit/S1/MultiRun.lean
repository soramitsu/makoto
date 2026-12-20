import MultiRec
import MultiCall

/-! Two-root execution. Both edges of a nested conditional continue at
the same site and temporary IDs, even when the branch skipped sites.
The reference computation threads both updated lists through each
subsequent call, join, loop cut and recursive descent. -/
namespace Makoto.S1.Multi

def Code.run (src : Nat) : Code → Nat → Nat → Frame → Option Frame
  | .done,_,_,s => some s
  | .call rev fixed more,site,dst,s => do
    let t ← step rev fixed site src dst s
    more.run src (site+3) (dst+2) t
  | .guard cap yes more,site,dst,s => do
    let t ← (execute ⟨6,site⟩ s
      (.bind dst (.binary .lt (.copy src) (.const (.num .usize cap))))).toOption
    let u ← if ← (Dynamic.flagAt (site+1) t dst).toOption then
      yes.run src (site+2) (dst+1) t
    else some t
    more.run src (site+2+yes.sites) (dst+1+yes.temps) u

def Code.effect (k : Nat) (x : Int) : Code → Roots → Roots
  | .done,a => a
  | .call rev fixed more,a => more.effect k x (changed rev fixed k x a)
  | .guard cap yes more,a => more.effect k x (if k < cap then yes.effect k x a else a)

def Code.guarded (c : Code) (limit : Nat) (s : Frame) : Option Frame := do
  let t ← (execute ⟨6,0⟩ s (.bind 4 (.binary .lt (.copy 2) (.const (.num .usize limit))))).toOption
  if ← (Dynamic.flagAt 1 t 4).toOption then c.run 2 2 5 t else return t

def Code.rounds (c : Code) (delta : Nat) : Nat → Frame → Option Frame
  | 0,_ => none
  | fuel+1,s => do
    let t ← (execute ⟨6,2⟩ s (.bind 5 (.binary .gt (.copy 4) (.const (.num .usize 0))))).toOption
    if ← (Dynamic.flagAt 1 t 5).toOption then
      let u ← (execute ⟨6,3⟩ t
        (.bind 6 (.binary .sub (.copy 4) (.const (.num .usize delta))))).toOption
      let v ← (execute ⟨6,4⟩ u (.assign ⟨4,[]⟩ (.copy 6))).toOption
      c.rounds delta fuel (← c.run 4 5 7 v)
    else return t

def Code.descent (c : Code) (delta : Nat) : Nat → Frame → Option Frame
  | 0,_ => none
  | fuel+1,s => do
    let t ← (execute ⟨6,0⟩ s (.bind 4 (.binary .gt (.copy 2) (.const (.num .usize 0))))).toOption
    if ← (Dynamic.flagAt 1 t 4).toOption then
      let u ← (execute ⟨6,2⟩ t
        (.bind 5 (.binary .sub (.copy 2) (.const (.num .usize delta))))).toOption
      let v ← c.run 5 3 6 u
      let (saved,input) ← Mixed.prepare v recPlan
      let out ← c.descent delta fuel input
      Mixed.finish recPlan saved out .unit
    else return t

def Shape.run (q : Shape) (s : Frame) (fuel : Nat) : Option Frame :=
  match q.form with
  | .branch limit => q.code.guarded limit s
  | .loop _ _ d => do
    let t ← (execute ⟨6,0⟩ s (.bind 4 (.use (.copy 2)))).toOption
    q.code.rounds d fuel t
  | .recur _ d => q.code.descent d fuel s

def Code.sweep (c : Code) (x : Int) : Nat → Roots → Roots
  | 0,a => a
  | k+1,a => c.sweep x k (c.effect k x a)

def Shape.output (q : Shape) (i : Nat) (x : Int) (a : Roots) :=
  match q.form with
  | .branch l => if i < l then q.code.effect i x a else a
  | _ => q.code.sweep x i a

def start : Dynamic.Form → Nat
  | .branch .. => 5
  | .loop .. => 7
  | .recur .. => 6

def requires (i : Nat) : Dynamic.Form → Prop
  | .branch .. => True
  | .loop limit .. | .recur limit .. => i ≤ limit

structure State (n m : Nat) (s : Frame) (a : Roots) : Prop where
  p : s 0 = some (.array a.1)
  q : s 1 = some (.array a.2)
  left : Cells n a.1
  right : Cells m a.2

def Stable (lo hi : Nat) (s t : Frame) :=
  ∀ j, 1 < j → (j < lo ∨ hi ≤ j) → t j = s j

def Complete (q : Shape) (dst : Nat) (s : Frame) (i : Nat)
    (run : Nat → Option Frame) (a : Roots) :=
  ∃ t, (∀ fuel, i < fuel → run fuel = some t) ∧ State q.n q.m t a ∧
    Stable 4 (dst + q.code.temps) s t

variable {s t u : Frame} {lo hi l h j n m : Nat} {a : Roots}

theorem Stable.trans (a : Stable lo hi s t) (b : Stable lo hi t u) : Stable lo hi s u :=
  fun j pos off => (b j pos off).trans (a j pos off)

theorem Stable.widen (a : Stable lo hi s t) (lower : l ≤ lo) (upper : hi ≤ h) :
    Stable l h s t := fun j pos off => a j pos (by omega)

theorem Stable.slot (s : Frame) (v : Value) (lower : lo ≤ j) (upper : j < hi) :
    Stable lo hi s (setSlot s j (some v)) := fun _ _ off => slot_frame _ _ (by omega)

theorem State.slot (ok : State n m s a) (v : Value) (pos : 1 < j) :
    State n m (setSlot s j (some v)) a :=
  ⟨(slot_frame _ _ (by omega)).trans ok.p,(slot_frame _ _ (by omega)).trans ok.q,
    ok.left,ok.right⟩

end Makoto.S1.Multi
