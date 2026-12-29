import HostCellEntryPublication

/-! Connect the arbitrary unread suffix to the original main function
    and its source contract. No successful service result is inferred
    on the two-grant path. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

namespace Transcript
variable {rs : Machine.Tape obs} {r : Report obs}

open HostReserve.VC.Package.Echo.Parent (emptyObs root inputsAt)
open Mutex.Accept
open Mutex.Accept.Nested.After.Minimum

variable {chain : Mutex.Chain} {x : Report emptyObs} {replies : Race.Tape}
    {m : Mutex.Machine} {tape : Race.Tape}

open Mutex.Accept.Choices (Forced Solo)
variable {w v : Mutex.Start} {d : Request} {wrap : Wrap} {pool : Mutex.Table}
    {kind : Tasks.Kind} {value : Option Raw.Full.Value}

theorem denialPost [Meaning] (h : Bounded p f c t o m tape) (no : (o 0 && o 1) = false) :
    ∀ store, Promises p f [] store (number 2 .U8) := by
  obtain ⟨k,path⟩ := (h 0 _ .here).2.2.2.1
  obtain ⟨_,_,_,_,_,_,done⟩ := h k _ path
  exact (done _ (by simp [destination,Decision.verdict,no])).2.2

theorem publicationFromBytes (ok : inspected bs = some (p,chain,x)) :
    (∀ u, Raw.Represents bs u ↔ u = p) ∧ EchoProgram.Release p ∧
    (∀ tail : Race.Tape, ∃ replies : Race.Tape, agrees replies x.log ∧ unused replies x.log = tail) ∧
    (∃ model, Follows p model) ∧
    ∀ model, Follows p model → @Joined.Ordinary model p ∧
      ∃ f c t, @Joined.Execution model p chain f c t ∧
        ∀ replies, agrees replies x.log → ∀ o, Published p chain x f c t o replies ∧
          ((o 0 && o 1) = false → ∀ store, @Promises model p f [] store (number 2 .U8)) := by
  obtain ⟨entry,listenOk⟩ := inspectSound ok
  obtain ⟨unique,rows,model,all⟩ := release entry
  refine ⟨unique,rows,(listener listenOk).2.2.2.1,model,?_⟩
  intro meaning law
  letI : Meaning := meaning
  obtain ⟨ordinary,f,c,t,execution,base⟩ := all meaning law
  refine ⟨ordinary,f,c,t,execution,?_⟩
  intro replies same o
  have main := execution.contract
  exact ⟨publication ok same main.slot main.first main.frame o,
    denialPost ((base o).2 (Race.system p replies o) replies)⟩

#print axioms denialPost
#print axioms publicationFromBytes
end Transcript
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
