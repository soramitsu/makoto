import HostProjectedRangeIndex

/-! A control search visits every branch allowed by the rank
    checker. The callback carries only facts obtained from declarations
    or instruction semantics and never inspects the input store. -/
namespace Makoto.S1.HostReserve.Projected.Ranges
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Arg} {oracle : Heap.Oracle}
    {facts : Facts} {x : Int}

def follow (p : Schema.Program) (c : Config Window) (hint : Option Nat) (facts : Facts)
    (walk : Config Window → Option Nat → Facts → Bool) (b : Bool) : Bool :=
  let e := next p c b
  match e.status with
  | .running => walk e.state (carry p hint c.live.stack) (advance p facts c.live.stack)
  | .returned => true
  | _ => false

def scan (p : Schema.Program) : Nat → Config Window → Option Nat → Facts → Bool
  | 0,_,_,_ => false
  | n+1,c,hint,facts =>
    let visit := follow p c hint facts (scan p n)
    current p c facts && visit false &&
      (choices hint c.live.stack).any fun ask => !ask || visit true

theorem successor {b : Bool} (pass : scan p (n+1) c hint facts = true)
    (selected : b = true → choices hint c.live.stack = some true)
    (running : (next p c b).status = .running) :
    scan p n (next p c b).state (carry p hint c.live.stack) (advance p facts c.live.stack) = true := by
  simp only [scan,Bool.and_eq_true] at pass
  have valid : follow p c hint facts (scan p n) b = true := by
    cases b with
    | false => exact pass.1.2
    | true => simpa [selected rfl] using pass.2
  simpa only [follow,running] using valid

#print axioms successor
end Makoto.S1.HostReserve.Projected.Ranges
