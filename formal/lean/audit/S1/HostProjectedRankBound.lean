import HostProjectedRankIndices

/-! An additional traversal checks the subscripts of every priced branch.
    This is independent of the final execution's allocations and data.
    Index coverage can be omitted when classifying resource failures. -/
namespace Makoto.S1.HostReserve.Projected.Controls
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Arg} {oracle : Heap.Oracle}

def after (p : Schema.Program) (c : Config Window) (hint : Option Nat)
    (walk : Config Window → Option Nat → Bool) (b : Bool) : Bool :=
  let e := next p c b
  match e.status with
  | .running => walk e.state (carry p hint c.live.stack)
  | .returned => true
  | _ => false

def bounded (p : Schema.Program) : Nat → Config Window → Option Nat → Bool
  | 0,_,_ => false
  | n+1,c,hint =>
    let visit := after p c hint (bounded p n)
    site p c && visit false &&
      (choices hint c.live.stack).any fun ask => !ask || visit true

theorem boundedNext {b : Bool} (enough : bounded p (n+1) c hint = true)
    (selected : b = true → choices hint c.live.stack = some true)
    (running : (next p c b).status = .running) :
    bounded p n (next p c b).state (carry p hint c.live.stack) = true := by
  simp only [bounded,Bool.and_eq_true] at enough
  have valid : after p c hint (bounded p n) b = true := by
    cases b with
    | false => exact enough.1.2
    | true => simpa [selected rfl] using enough.2
  simpa only [after,running] using valid

theorem noLimits {bytes : List UInt8} {code : Block} {steps ticks : Nat}
    (checked : CallsFlow.verify bytes a ids depth = some (p,root,s,code))
    (cost : price p n (Flow.initialAt a code) none = some r)
    (space : Room a.budget a.fuel (Flow.initialAt a code) r)
    (bad : entry bytes a = .rejected .limit steps ticks) : False := by
  rcases CallsFlow.refusals checked bad with ⟨zero,_⟩|⟨_,_,_,_,path,_,_,reason⟩
  · have dep := space.stack
    omega
  obtain ⟨_,le,paid,depth⟩ := live cost space (by intro _ no; contradiction) path
  rcases reason with ⟨_,short|spent|⟨full,_⟩⟩|⟨fail,_⟩
  · omega
  · rw [paid] at spent; contradiction
  · omega
  · contradiction

#print axioms boundedNext
#print axioms noLimits
end Makoto.S1.HostReserve.Projected.Controls
