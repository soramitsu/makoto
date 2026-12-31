import HostProjectedLengthIndex

/-! The control traversal works for any bound analysis that
    establishes local safety and transports its facts across the actual
    memory effect. The analysis itself sees only decoded control. -/
namespace Makoto.S1.HostReserve.Projected.Lengths
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Arg} {oracle : Heap.Oracle}
    {rel : Links} {x : Int}

structure Tracker (α : Type) where
  check : Schema.Program → Config Window → α → Bool
  nextFacts : Schema.Program → α → Spine Window → α
  valid : Store → α → Prop
  safe : ∀ {obs : Machine.Obs} {p ids root} {a : Request obs} {c m state},
    CallsFlow.Ready p ids root a c m → valid m.host.calls.live.store state →
    check p c state = true → ¬ Flow.Bad c m
  keep : ∀ {obs : Machine.Obs} {p oracle root} {m : HostBox.Memory obs}
      {d stack state}, valid m.host.calls.live.store state →
    effectAt machine (engine obs oracle) p root m stack = .ok d →
    valid d.data.host.calls.live.store (nextFacts p state stack)

abbrev Both := Ranges.Facts × Links

def paired : Tracker Both where
  check p c E := siteOK p c E.1 E.2
  nextFacts p E stack := (Ranges.advance p E.1 stack,advance p E.2 stack)
  valid s E := Ranges.Valid s E.1 ∧ Valid s E.2
  safe ready holds ok := noBounds ready holds.1 holds.2 ok
  keep holds ok := ⟨Ranges.step holds.1 ok,step holds.2 ok⟩

namespace Tracker
variable {α : Type} (T : Tracker α) {facts : α}

def follow (p : Schema.Program) (c : Config Window) (hint : Option Nat) (facts : α)
    (walk : Config Window → Option Nat → α → Bool) (b : Bool) : Bool :=
  let e := next p c b
  match e.status with
  | .running => walk e.state (carry p hint c.live.stack) (T.nextFacts p facts c.live.stack)
  | .returned => true
  | _ => false

def scan (p : Schema.Program) : Nat → Config Window → Option Nat → α → Bool
  | 0,_,_,_ => false
  | n+1,c,hint,facts =>
    let visit := T.follow p c hint facts (scan p n)
    T.check p c facts && visit false &&
      (choices hint c.live.stack).any fun ask => !ask || visit true

theorem successor {b : Bool} (pass : T.scan p (n+1) c hint facts = true)
    (selected : b = true → choices hint c.live.stack = some true)
    (running : (next p c b).status = .running) :
    T.scan p n (next p c b).state (carry p hint c.live.stack) (T.nextFacts p facts c.live.stack) = true := by
  simp only [scan,Bool.and_eq_true] at pass
  have valid : T.follow p c hint facts (T.scan p n) b = true := by
    cases b with
    | false => exact pass.1.2
    | true => simpa [selected rfl] using pass.2
  simpa only [follow,running] using valid

#print axioms successor
end Tracker
end Makoto.S1.HostReserve.Projected.Lengths
