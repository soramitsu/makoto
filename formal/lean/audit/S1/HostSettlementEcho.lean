import HostSettlementRequest
import HostPayloadRetire
import HostCellEntryStreams

/-! Verify a request at Echo's only remaining body. Reconstruct the
    projected operations from the two allocation cursor changes.
    The driver is a parameter. A passing request is not a proof of
    the other startup paths or of all environments. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open Tasks.Selection.Terminal.Search
open HostReserve.VC (actual snapshot attach boot)
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {bs : List UInt8} {obs : Machine.Obs}
    {input : HostReserve.VC.Input} {c : Raw.Config Raw.Window} {t : Store}
    {a : HostBox.Request obs} {o : Heap.Oracle} {rs : Machine.Tape obs} {q : Node obs}
    {rest : Driver obs} {rates : Nat → Nat} {limit : Bool} {n : Nat}
    {policy : Sweep.Policy (Node obs) Raw.Full.Value} {heap : SharedHeap.State}
    {answers : Bounded.Responses obs} {test : Raw.Full.Value → Bool}

open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Coverage.Transcript.ServiceRows
open Ukehi

namespace Denial

abbrev Pool := Tasks.Pool (Node emptyObs) Raw.Full.Value
def cursor (r : Pool) : Nat :=
  match r.tasks.read 1 with
  | some (.live _ q) => q.data.next
  | _ => 0

def rules : Sweep.Policy (Node emptyObs) Raw.Full.Value where
  view := CellStep.Mutex.Lifetime.owners (100 + ·)
  read _ := []
  changes r z :=
    match cursor r,cursor z with
    | 0,1 => [.allocate 9 (.Move 0)]
    | 1,2 => [.bind 9 12,.allocate 14 (.Move 1)]
    | _,_ => []
  release j cell :=
    match j,cell.kind with
    | 1,.mutex | 2,.atomic => true
    | _,_ => false

def fresh : SharedHeap.State :=
  ⟨⟨⟨[Raw.Full.unit,Raw.Full.unit] ++ List.replicate 16 Raw.Full.empty,[],[]⟩,0,[101,102]⟩,[]⟩

def status (v : Raw.Full.Value) := v == number 2 .U8

def inspect (bs : List UInt8) (profile : String) (base : List UInt8) (rows : List (List UInt8))
    (a : HostBox.Request emptyObs) (rest : Driver emptyObs) (n : Nat) := do
  let (p,t,ids) ← review bs profile base rows 2 108 a rest closed rules fresh status n
  let f ← p.fns[a.fid]?
  guard (p.package == "echo" && a.fid == 10 && ids == [10] && f.ensures.isEmpty)
  return (p,t,f)

theorem valid : SharedHeap.Good fresh := by
  refine ⟨?_,?_,?_⟩
  · simp [fresh,SharedHeap.State.books,Store.inventory,Store.ids,Raw.Full.unit,
      Raw.Full.empty,Raw.Full.Value.owners,Raw.Full.Kind.owns]
  · decide
  · intro i hi; contradiction

variable {a : HostBox.Request emptyObs} {rest : Driver emptyObs} {packet : Packet}
    {profile : String} {base : List UInt8} {rows : List (List UInt8)}

theorem read (ok : inspect bs profile base rows a rest n = some (p,packet,f)) :
    review bs profile base rows 2 108 a rest closed rules fresh status n = some (p,packet,[10]) ∧
    p.package = "echo" ∧ a.fid = 10 ∧ p.fns[a.fid]? = some f ∧ f.ensures = [] := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at ok
  obtain ⟨_,_,_,ran,_,hit,_,⟨⟨⟨package,fid⟩,rfl⟩,ensures⟩,rfl,rfl,rfl⟩ := ok
  exact ⟨ran,package,fid,hit,ensures⟩

theorem certified (ok : inspect bs profile base rows a rest n = some (p,packet,f)) :
    (∀ z, Raw.Represents bs z ↔ z = p) ∧
    (∃ m, Raw.Full.Goal.Follows p m) ∧
    (∀ m, Raw.Full.Goal.Follows p m → ∀ cursor drivers i, i ≠ 10 →
      @Coverage.Transcript.Row m p cursor drivers i) ∧
    ∀ m : Meaning, @Result emptyObs m p a f rest false (Dispatch.read bs a) ∧
      ∃ q k, Dispatch.read bs a = .handoff q ∧ k ≤ n ∧
        Sweep.Safe (machine p a.budget a.oracle rest) rules a.oracle status (n-k) a.fid q fresh := by
  obtain ⟨ran,_,_,hit,ensures⟩ := read ok
  obtain ⟨decoded,model,others⟩ := outside (unpack ran).1
  refine ⟨decoded,model,fun m h cursor drivers i ne => others m h cursor drivers i (by simpa using ne),?_⟩
  intro m
  letI : Meaning := m
  have post : Bounded.SoundResult p f a status := by
    intro v _ store clause mem
    rw [ensures] at mem
    contradiction
  exact (requested ran hit exactClosed valid post).2.2

#print axioms valid
#print axioms read
#print axioms certified
end Denial
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected
