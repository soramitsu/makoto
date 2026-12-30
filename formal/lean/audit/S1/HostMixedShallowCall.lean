import HostMixedListenReady
import HostHeapDepthProof

/-! Project an execution onto a stack with one fewer frame. A new
    limit occurs precisely when an ordinary call has used the last
    available frame. Returning, reading input and builtin operations
    keep their ordinary results. The comparison includes the byte
    stream, the moved values and the complete list of saved frames. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader
variable {p : Schema.Program} {obs : Machine.Obs} {f g : Schema.Func}
    {b u : Raw.Budget} {c z : Raw.Config Raw.Window}
    {s : Machine.Memory obs} {o : Heap.Oracle} {n k : Nat}
    {up : Calls.Nest.Parent} {m : Calls.State}
    {d : Machine.Change obs} {out : Machine.Nest.AnswerOf Raw.Window obs}

namespace Limit
variable {bs : List UInt8} {req : HostBox.Request obs} {r : Sample obs}

namespace Decision
open EchoParent (FailureSpans listenSite status)
open EchoReceive (putOther numberLive numberFree bitLive bitFree)
variable {x : Second obs} {s₀ : Store} {fd : Int} {i : Nat} {t : Schema.Ty}
    {v : Raw.Full.Value}
variable {q : Plan} {addr : Int} {cap : Nat}
variable {y : Trial obs}

namespace Shallow
open HostReserve.VC.Depth (boost)
variable {l t : HostBox.Memory obs} {a : HostBox.Change obs}
    {j : Constructor.Request} {rest : Driver obs}

def trim (s : Calls.State) := {s with room := s.room-1}

def project {α : Type} (room : α → Nat) (lower : α → α) : X α → X α
  | .error why => .error why
  | .ok d => if room d = 0 then .error .limit else .ok (lower d)

private theorem same {α β : Type} {room : β → Nat} {lower : β → β}
    {z : X α} {a b : α → X β}
    (next : ∀ v, a v = project room lower (b v)) :
    (z >>= a) = project room lower (z >>= b) := by
  cases z with
  | error => rfl
  | ok v => exact next v

def lowered (d : Calls.Change) := {d with data := trim d.data}
def output := project (fun d : Calls.Change => d.data.room) lowered

variable {dst : Option Nat} {args : List Schema.Arg} {ghosts : List Schema.Spec}

theorem called :
    Calls.call p m dst i args ghosts = output (Calls.call p (boost 1 m) dst i args ghosts) := by
  unfold Calls.call output
  apply same; intro
  apply same; intro
  apply same; rintro ⟨_,_,_,_⟩
  apply same; intro
  cases room : m.room with
  | zero => simp [boost,room,require,bind,Except.bind,pure,Except.pure,project]
  | succ n =>
    simp [boost,room,require,bind,Except.bind,pure,Except.pure,project,lowered,trim]

theorem answered :
    Calls.answer p m s₀ v = output (Calls.answer p (boost 1 m) s₀ v) := by
  unfold Calls.answer output
  simp only [boost]
  cases m.saved with
  | nil => simp [project,lowered,trim]
  | cons up tail =>
    apply same; intro
    apply same; rintro ⟨_,_⟩
    apply same; intro
    apply same; intro
    simp [pure,Except.pure,project,lowered,trim]

theorem served {op : HeapOp} : Calls.serve p m op g dst i args ghosts =
    output (Calls.serve p (boost 1 m) op g dst i args ghosts) := by
  unfold Calls.serve output
  apply same; intro
  apply same; rintro ⟨_,_,_,_⟩
  apply same; intro
  apply same; rintro ⟨_,_,_⟩
  apply same; intro
  simp only [Calls.answer,boost,bind_assoc]
  apply same; intro
  apply same; rintro ⟨_,_⟩
  apply same; intro
  apply same; intro
  simp [bind,Except.bind,pure,Except.pure,project,lowered,trim]

theorem reached : Calls.reach p m dst i args ghosts =
    output (Calls.reach p (boost 1 m) dst i args ghosts) := by
  unfold Calls.reach output
  apply same; intro g
  cases Calls.opOf g with
  | some => exact served
  | none =>
    cases Calls.output g dst args ghosts with
    | some out =>
      unfold Calls.emit
      simp only [boost]
      split <;> simp [project,lowered,trim]
    | none =>
      dsimp only
      split
      · unfold Calls.receive
        apply same; intro
        simp [boost,pure,Except.pure,project,lowered,trim]
      · exact called

theorem performed {op : StmtKind} :
    Calls.perform p m op = output (Calls.perform p (boost 1 m) op) := by
  unfold Calls.perform output
  apply same; intro
  apply same; intro
  split
  · exact reached
  · rename_i arg
    cases arg with
    | none => exact answered
    | some => apply same; rintro ⟨_,_⟩; exact answered
  · apply same; intro
    simp [boost,pure,Except.pure,project,lowered,trim]

theorem branch {arg : Schema.Operand} :
    Calls.branch m arg = output (Calls.branch (boost 1 m) arg) := by
  unfold Calls.branch output
  apply same; intro
  apply same; intro
  simp [boost,pure,Except.pure,project,lowered,trim]

#print axioms called
#print axioms answered
#print axioms served
#print axioms reached
#print axioms performed
#print axioms branch
end Shallow
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
