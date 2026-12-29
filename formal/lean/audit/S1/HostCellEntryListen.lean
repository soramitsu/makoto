import HostCellEntryCapture

/-! Pin the replies actually used by Echo. In particular, a request for
    an inadmissible file descriptor cannot pass via the fallback reply.
    Check the early return and the successful constructor path separately. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

namespace Transcript

variable {rs : Machine.Tape obs} {i : Nat} {stock : List Nat}
    {stack : Raw.Spine Raw.Window} {d : HostBox.Change obs}

open HostReserve.VC.Package.Echo.Parent (emptyObs grant inputsAt)

variable {fd : Int} {x : Report emptyObs}

def trial (fd : Int) := {original grant with tape := inputsAt fd}

def summary (xs : Log) : List (Host.Record × Int × Host.Bytes) :=
  xs.map fun e => (e.1.call.op,e.2.status,e.2.written)

def responses (fd : Int) : List (Host.Record × Int × Host.Bytes) :=
  [(.envGet,-2,List.replicate 8 0),(.envGet,-2,List.replicate 8 0),(.listen,fd,[])]

def turns (fd : Int) : Nat := if fd < 0 then 29 else 32
def ticks (fd : Int) : Nat := if fd < 0 then 27 else 28
def expected (fd : Int) : Option Raw.Full.Value := if fd < 0 then some (number 1 .U8) else none

def oneByte : Option Raw.Full.Value → Bool
  | some (.node (.number i .U8) []) => decide (i = 1)
  | _ => false

theorem byte {v : Option Raw.Full.Value} (h : oneByte v = true) : v = some (number 1 .U8) := by
  unfold oneByte at h
  split at h <;> try contradiction
  rename_i i
  rw [of_decide_eq_true h]
  rfl

def approved (fd : Int) (x : Report emptyObs) : Bool :=
  decide (summary x.log = responses fd) &&
  decide (x.length = turns fd ∧ x.ctrl.ticks = ticks fd) &&
  (if fd < 0 then oneByte x.result else
    x.result.isNone && decide (Raw.Full.place Raw.machine x.ctrl.live.stack = 12))

def listen (bs : List UInt8) (fd : Int) : Option (Schema.Program × Report emptyObs) := do
  let (p,x) ← read bs (trial fd)
  guard (approved fd x)
  return (p,x)

structure Reviewed (bs : List UInt8) (fd : Int) (p : Schema.Program) (x : Report emptyObs) : Prop where
  decoded : read bs (trial fd) = some (p,x)
  replies : summary x.log = responses fd
  steps : x.length = turns fd
  clock : x.ctrl.ticks = ticks fd
  status : x.result = expected fd
  site : 0 ≤ fd → Raw.Full.place Raw.machine x.ctrl.live.stack = 12

theorem reviewed (ok : listen bs fd = some (p,x)) : Reviewed bs fd p x := by
  simp only [listen,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,h,_,valid,rfl,rfl⟩ := ok
  simp only [approved,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨replies,steps,clock⟩,check⟩ := valid
  split at check
  · rename_i neg
    exact ⟨h,replies,steps,clock,by rw [expected,if_pos neg];exact byte check,by omega⟩
  · rename_i le
    simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,decide_eq_true_eq] at check
    exact ⟨h,replies,steps,clock,by rw [expected,if_neg le];exact check.1,fun _ => check.2⟩

#print axioms reviewed

end Transcript

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
