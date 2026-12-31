import HostProjectedFlowCode

/-! A continuation carries a derivation for its remaining instructions
    and the static post-state expected by the next frame. No structural
    bound restricts how many times a certified loop can be visited. -/
namespace Makoto.S1.HostReserve.Projected.Flow
open Schema Raw Full HostLive HostBox StaticBox
open StaticBox.Lap.Nested
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st u v w inv back : Static.St}
    {op : StmtKind} {site tick depth n : Nat} {loc : Schema.Span} {post : Option Static.St}
    {xs ys code : Block} {cond : Schema.Operand} {l : Raw.Loop}
variable {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs}
    {k : Spine Window} {x y : Window} {c : Config Window} {first : Bool}

structure Cycle (p : Schema.Program) (f : Func) (l : Raw.Loop)
    (inv u v back : Static.St) : Prop where
  head : Code p f inv l.head (some u)
  test : Static.operand p f u l.cond = some (.Bool,v)
  body : Code p f v l.body (some back)
  stable : Static.Sub p f back inv

inductive Route (p : Schema.Program) (f : Func) : Static.St → Spine Window → Prop
  | block {x k st u post : _} (weaker : Static.Sub p f st u)
      (code : Code p f u (machine.rest x) post)
      (next : ∀ v, post = some v → Route p f v k) :
      Route p f st (.block x::k)
  | top {inv u v back l k first : _}
      (cycle : Cycle p f l inv u v back) (next : Route p f v k) :
      Route p f inv (.loop l .top first::k)
  | head {inv u v back l k : _}
      (cycle : Cycle p f l inv u v back) (next : Route p f v k) :
      Route p f u (.loop l .head false::k)
  | body {inv u v back l k : _}
      (cycle : Cycle p f l inv u v back) (next : Route p f v k) :
      Route p f back (.loop l .body false::k)

def cursor (fid tick : Nat) (k : Spine Window) : Config Window :=
  ⟨⟨fid,k,false,false⟩,[],tick⟩

def Ready (p : Schema.Program) (f : Func) (a : Request obs)
    (c : Config Window) (m : HostBox.Memory obs) : Prop :=
  ∃ st k tick, c = cursor a.fid tick k ∧ Context p f a st m ∧ Route p f st k

theorem weaker (h : Context p f a st m) (sub : Static.Sub p f st u) : Context p f a u m :=
  ⟨h.standing,⟨h.frame.active,h.frame.shared,h.frame.shape,sub _ h.frame.model,h.frame.tickets⟩,
    h.sized,h.alone,h.names⟩

theorem beginBlock (checked : Code p f st code (some u)) (next : Route p f u k) :
    Route p f st (.block (machine.start code)::k) := by
  apply Route.block (u := st) (post := some u) .refl
  · rw [machine.init]; exact checked
  rintro _ eq
  cases eq
  exact next

theorem initial (checked : Code p f st code none) :
    Route p f st [.block (machine.start code)] := by
  apply Route.block (u := st) (post := none) .refl
  · rw [machine.init]; exact checked
  intro _ no
  contradiction

#print axioms weaker
#print axioms beginBlock
#print axioms initial
end Makoto.S1.HostReserve.Projected.Flow
