import CrossSyntax
import ArrayBody
import Heap
import Switch

/-! One reached call. Helpers with a box allocate before their range
checks. The switch consumes the option and only its successful arm
moves the fresh box. A failed allocation skips both ranges and the call. -/
namespace Makoto.S1.Cross

def Shape.payload (q : Shape) (xs : List Value) (k : Nat) (x : Int) : Value :=
  match q.source with
  | .get .. => xs[k+q.gap]?.getD .unit
  | _ => .num .u8 x

def Shape.changed (q : Shape) (xs : List Value) (k : Nat) (x : Int) (grant : Bool) :=
  if q.boxed && !grant then xs else xs.set k (q.payload xs k x)

def Shape.bounds (q : Shape) (site src dst : Nat) (s : Frame) : Option Frame := do
  let t ← (execute ⟨6,site⟩ s
    (.bind dst (.binary .add (.copy src) (.const (.num .usize q.first))))).toOption
  let u ← (execute ⟨6,site+1⟩ t
    (.range ⟨0,[]⟩ (.copy src) (.copy dst) (dst+1) (dst+2))).toOption
  let w ← (execute ⟨6,site+2⟩ u
    (.bind (dst+3) (.binary .add (.copy src) (.const (.num .usize q.gap))))).toOption
  (execute ⟨6,site+3⟩ w
    (.range ⟨0,[]⟩ (.copy (dst+3)) (.const (.num .usize q.hi)) (dst+4) (dst+5))).toOption

def Shape.invoke (q : Shape) (dst : Nat) (s : Frame) : Option Frame := do
  let call := q.arg dst
  let (saved,entry) ← Mixed.prepare s call.plan
  let out ← call.body entry
  Mixed.finish call.plan saved out .unit

def allocate (dst : Nat) (s : Frame) (grant : Bool) : Option (Bool × Frame) := do
  let (x,t) ← operand s (.copy 2)
  let (.allocated opt,_) ← Heap.run (fun _ => grant) 0 (.boxTryNew x) | none
  let u := setSlot t dst (some (.optional (opt.map Value.box)))
  let (v,f) ← operand u (.move dst)
  let bindBox := Switch.Pattern.bind 1 [some (dst+1)]
  if Switch.acceptsPattern bindBox v then return (true,← Switch.install (.move dst) bindBox v f)
  guard (Switch.acceptsPattern .none v)
  return (false,← Switch.install (.move dst) .none v f)

def Shape.step (q : Shape) (site src dst : Nat) (s : Frame) (grant : Bool) : Option Frame := do
  if q.boxed then
    let (yes,t) ← allocate dst s grant
    if yes then q.invoke (dst+2) (← q.bounds (site+2) src (dst+2) t) else some t
  else q.invoke dst (← q.bounds site src dst s)

variable {q : Shape} {k : Nat} {xs : List Value} {x : Int} {grant : Bool}

theorem Shape.changed_length (q : Shape) (xs : List Value) (k : Nat) (x : Int) (grant : Bool) :
    (q.changed xs k x grant).length = xs.length := by
  unfold changed
  split <;> simp

private theorem changed_allowed {mode : Access}
    (ok : ∀ a ∈ xs, a.allowed mode = true) :
    ∀ a ∈ q.changed xs k x grant, a.allowed mode = true := by
  unfold Shape.changed
  split
  · exact ok
  intro a m
  rcases List.mem_or_eq_of_mem_set m with h | rfl
  · exact ok _ h
  unfold Shape.payload
  split
  · cases e : xs[k+q.gap]? with
    | none => rfl
    | some y => exact ok y (List.mem_of_getElem? e)
  · rfl

theorem Shape.changed_live (live : ∀ a ∈ xs, a.allowed .read = true) :
    ∀ a ∈ q.changed xs k x grant, a.allowed .read = true := changed_allowed live

theorem Shape.changed_copyable (copyable : ∀ a ∈ xs, a.allowed .copy = true) :
    ∀ a ∈ q.changed xs k x grant, a.allowed .copy = true := changed_allowed copyable

end Makoto.S1.Cross
