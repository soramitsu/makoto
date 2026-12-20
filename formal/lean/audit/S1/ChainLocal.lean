import ChainSyntax
import Heap
import Switch
import MixedAdapter
import WindowLists
import Instructions

/-! One box allocation and three range checks in a single caller frame.
The fresh option and box occupy the two slots before the six endpoints.
On failure the option is consumed and no range is evaluated. -/
namespace Makoto.S1.Chain

abbrev Roots := Nat → List Value

structure State (sizes : Nat → Nat) (s : Frame) (a : Roots) : Prop where
  root : ∀ i, i < 3 → s i = some (.array (a i))
  size : ∀ i, i < 3 → (a i).length = sizes i
  live : ∀ i, i < 3 → ∀ v ∈ a i, v.allowed .read = true
  copyable : ∀ i, i < 3 → ∀ v ∈ a i, v.allowed .copy = true

def Call.changed (g : Call) (a : Roots) (k : Nat) (x : Int) (grant : Bool) : Roots :=
  fun j => if grant then
    if j = g.a then (a j).set k ((a g.b)[k]?.getD .unit)
    else if j = g.c then (a j).set k (.num .u8 x) else a j
  else a j

def allocate (dst : Nat) (s : Frame) (grant : Bool) : Option (Bool × Frame) := do
  let (x,t) ← operand s (.copy 4)
  let (.allocated opt,_) ← Heap.run (fun _ => grant) 0 (.boxTryNew x) | none
  let u := setSlot t dst (some (.optional (opt.map Value.box)))
  let (v,f) ← operand u (.move dst)
  let bindBox := Switch.Pattern.bind 1 [some (dst+1)]
  if Switch.acceptsPattern bindBox v then return (true,← Switch.install (.move dst) bindBox v f)
  guard (Switch.acceptsPattern .none v)
  return (false,← Switch.install (.move dst) .none v f)

def checkRange (site src dst root hi : Nat) (s : Frame) : Option Frame :=
  (execute ⟨6,site⟩ s (.range ⟨root,[]⟩ (.copy src)
    (.const (.num .usize hi)) dst (dst+1))).toOption

def Call.bounds (g : Call) (site src dst : Nat) (s : Frame) : Option Frame := do
  let t ← checkRange (site+2) src (dst+2) g.a g.hiA s
  let u ← checkRange (site+3) src (dst+4) g.b g.hiB t
  checkRange (site+4) src (dst+6) g.c g.hiC u

def put (s : Frame) : Option Frame := do
  let a ← (execute ⟨5,0⟩ s (.bounds 4 (.const (.num .usize 0)) ⟨0,[]⟩)).toOption
  let b ← (execute ⟨5,1⟩ a (.bounds 5 (.const (.num .usize 0)) ⟨1,[]⟩)).toOption
  let t ← (execute ⟨5,2⟩ b (.bind 6 (.load ⟨1,[.index 5]⟩))).toOption
  let u ← (execute ⟨5,3⟩ t (.assign ⟨0,[.index 4]⟩ (.copy 6))).toOption
  let c ← (execute ⟨5,4⟩ u (.bounds 7 (.const (.num .usize 0)) ⟨2,[]⟩)).toOption
  let v ← (execute ⟨5,5⟩ c (.bind 8 (.unbox (.move 3)))).toOption
  (execute ⟨5,6⟩ v (.assign ⟨2,[.index 7]⟩ (.copy 8))).toOption

def invoke (p : Mixed.Plan) (s : Frame) : Option Frame := do
  let (saved,entry) ← Mixed.prepare s p
  let out ← put entry
  Mixed.finish p saved out .unit

def Call.step (g : Call) (site src dst : Nat) (s : Frame) (grant : Bool) : Option Frame := do
  let (yes,t) ← allocate dst s grant
  if yes then invoke (g.plan dst) (← g.bounds site src dst t) else some t

end Makoto.S1.Chain
