import HostMixedPollingCarry

/-! Count-preserving state changes before the capacity comparison.
    The guard sees the original count and the configured bound. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (install eligible openAt receive send)
open EchoParent (SetupSpans testZero)
variable {p : Schema.Program} {f : Schema.Func}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n : Nat} {worker b : Raw.Budget} {o : Heap.Oracle}
    {a u : Mutex.Start} {t : Mutex.Table} {z : SetupSpans} {m : Mutex.Machine}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop}

namespace Polling
open Listener.Configured.Discovery (Lead stop one ordinary silentStep)
open Listener.Positive (steps)
variable {s : Store} {before after : Raw.Config Raw.Window} {i k : Nat}
    {ad : Raw.Advice} {tail : Raw.Spine Raw.Window} {first : Bool} {xs : List Nat}
open EchoParent (Spans onCode offCode doneCode retryCode acceptOp negative)
open EchoReceive (putOther bitLive bitFree numberLive numberFree)
variable {mark : Spans}
variable {arm1 arm2 inner : Raw.Block} {loc : Schema.Span} {value : Bool} {jSlot : Nat}


variable {hi lo : Schema.Span}
open Listener.Configured.Discovery (Path head)
open Relay.Entry.Suffix (seen)

variable {v w child : Mutex.Start} {base : Mutex.Machine}
open Listener.Configured (frame time)
open Worker.Joint.Single (cells)

variable {total : Nat} {rights : S1.Frame}

namespace Count
theorem write {ty : Schema.Ty} {val : Raw.Full.Value}
    (live : Count p f s fd cap total) (lo : 23 ≤ i) (decl : field f i ty = true)
    (fits : Raw.Full.fits p true 64 ty val = true) (free : val.owners = [])
    (slot : i = 26 → ∃ x, val = number x .I64) :
    Count p f (EchoReceive.put s i val) fd cap total := by
  refine ⟨⟨⟨live.toClean.write _ free,live.positive,live.signed,
    (putOther (by omega : i ≠ 3)).trans live.limit,
    (putOther (by omega : i ≠ 5)).trans live.listener,?_⟩,
    assigned live.shape decl fits,(putOther (by omega : i ≠ 12)).trans live.mutex,
    (putOther (by omega : i ≠ 17)).trans live.counter⟩,
    (putOther (by omega : i ≠ 21)).trans live.parent,
    (putOther (by omega : i ≠ 22)).trans live.count⟩
  unfold HostLive.available
  by_cases eq : i = 26
  · obtain ⟨x,rfl⟩ := slot eq
    subst i
    rw [live.toClean.atSlot (by decide : 26 ≤ 30)]
    rfl
  rw [putOther eq]
  exact live.avail

theorem flag (live : Count p f s fd cap total) (lo : 23 ≤ i) (ne : i ≠ 26)
    (decl : field f i .Bool = true) (bitValue : Bool) :
    Count p f (EchoReceive.put s i (bit bitValue)) fd cap total :=
  live.write lo decl (by cases bitValue <;> rfl) (bitFree _) (fun eq => False.elim (ne eq))

theorem status (live : Count p f s fd cap total) (lo : 23 ≤ i)
    (decl : field f i (.Int .I64) = true) (x : Int) (fits : Raw.Data.inRange .I64 x = true) :
    Count p f (EchoReceive.put s i (number x .I64)) fd cap total :=
  live.write lo decl fits (EchoReceive.numberFree ..) (fun _ => ⟨x,rfl⟩)

theorem branch (base : Frame p f a) (live : Count p f s fd cap total)
    (read : body[i]? = some ⟨.If (.Copy jSlot) arm1 arm2,k,loc⟩)
    (slot : s.locals[jSlot]? = some (bit value)) (paid : n < b.steps) :
    Listener.Positive.steps b p f (k::xs) (Mutex.movedTo a (cursor body i tail n) s) =
      Listener.Positive.steps b p f xs (Mutex.movedTo a
        (arm body i tail n (if value then arm1 else arm2)) s) := by
  refine Capacity.ordinary (mark := .enter) (ad := {condition := value})
    base live.toLocal read paid rfl rfl rfl (EchoParent.branchStep base.caller slot _ _) ?_
  have fetch : Raw.machine.fetch ⟨body,i⟩ =
      some (⟨.If (.Copy jSlot) arm1 arm2,k,loc⟩,⟨body,i+1⟩) := by
    simp [Raw.machine,Raw.advance,read]
  simp only [Raw.step,cursor,Raw.dispatch,fetch,Raw.fetch,Raw.locking,Bool.false_and,
    Bool.false_eq_true,ite_false,show ¬ n+1 > b.steps by omega]
  cases value <;> rfl

theorem pop (base : Frame p f a) (live : Count p f s fd cap total)
    (read : inner[k]? = none) (b : Raw.Budget) (n : Nat) :
    Listener.Positive.steps b p f (0::xs)
      (Mutex.movedTo a (cursor inner k (.block ⟨body,i⟩ :: tail) n) s) =
      Listener.Positive.steps b p f xs (Mutex.movedTo a (cursor body i tail n) s) := by
  let v := Mutex.movedTo a (cursor inner k (.block ⟨body,i⟩ :: tail) n) s
  have fetch : Raw.machine.fetch ⟨inner,k⟩ = none := by simp [Raw.machine,Raw.advance,read]
  have typed : (Mutex.generic grant).shape p f v.data = true := (base.valid live.toLocal _).1
  have clear : vacant v.data = true := (base.valid live.toLocal _).2
  change Listener.Positive.steps b p f (0::xs) v = _
  have eq : v.ctrl = cursor inner k (.block ⟨body,i⟩ :: tail) n := rfl
  rw [Listener.Positive.steps]
  simp only [runPathAt,eq,cursor,HostReserve.VC.atTop,fetch,Raw.Full.place,Mutex.independent,
    spent,effectAt,Raw.step,Raw.dispatch,Raw.fetch,Raw.moving,typed,clear,
    Option.map_none,Option.getD_none,Option.isSome_none,Option.isNone_none,
    beq_self_eq_true,Bool.not_false,Bool.false_and,Bool.and_self,
    guard,ite_true,Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  rfl

theorem next (live : Count p f s fd cap total) (src : Script p f l mark) :
    Count p f (tested s cap) fd cap total ∧ Count p f (selected s cap) fd cap total ∧
    Count p f (checked s cap) fd cap total ∧ (checked s cap).locals[24]? = some (bit false) := by
  have first : Count p f (tested s cap) fd cap total :=
    live.flag (by decide) (by decide) src.bounded _
  have second : Count p f (selected s cap) fd cap total := by
    unfold selected
    split
    · exact first
    exact first.flag (by decide) (by decide) src.full _
  exact ⟨first,second,second.flag (by decide) (by decide) src.stop _,
    second.toClean.atSlot (by decide) _⟩

theorem choose (base : Frame p f a) (live : Count p f s fd cap total) (src : Script p f l mark)
    (paid : n+2 ≤ b.steps) :
    Listener.Positive.steps b p f (33::34::xs) (Mutex.movedTo a (cursor l.body 0 tail n) s) =
      Listener.Positive.steps b p f xs (Mutex.movedTo a
        (arm l.body 1 tail (n+1) (if cap = 0 then offCode mark else onCode mark))
        (tested s cap)) := by
  obtain ⟨_,read⟩ := src.test
  obtain ⟨_,fork⟩ := src.choice
  have first := (next live src).1
  have eval : Raw.Full.compute s (testZero .Ne) =
      .ok (bit (decide (cap ≠ 0)),s) := by simpa using EchoParent.zeroTest live.limit false
  have slot : (tested s cap).locals[23]? = some (bit (decide (cap ≠ 0))) :=
    live.toClean.atSlot (by decide) _
  refine (Capacity.bind base first.toLocal read (by omega : n < b.steps)
    (EchoParent.bindStep base.caller live.toClean (by decide) eval (bitLive _))).trans ?_
  refine (branch (xs := xs) (tail := tail) base first fork slot
    (by omega : n+1 < b.steps)).trans ?_
  by_cases zero : cap = 0 <;> simp [zero]


#print axioms write
#print axioms flag
#print axioms status
#print axioms branch
#print axioms pop
#print axioms next
#print axioms choose
end Count
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
