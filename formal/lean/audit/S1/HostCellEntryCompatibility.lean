import HostCellEntryStart

/-! Declining every handoff gives back the ordinary obligations
    exactly. In particular, a decoded constructor on a reached path
    cannot admit an ordinary proof by changing the postcondition. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

variable {u : Raw.Budget} {z : Raw.Config Raw.Window} {v : HostBox.Memory obs}
    {m : Nat}

namespace Dispatch

variable {stack : Raw.Spine Raw.Window} {out : Transcript.Run obs} {d : HostBox.Change obs}
    {hit : Option (Node obs)}

namespace Rules

open HostReserve.VC (snapshot attach fill strip operation nextAt agree select)

variable {st : State} {rs tail : Machine.Tape obs} {act : X Change}
  {Q : Goal} {J : Continue} {allow : Bool}

open HostReserve.VC (Input actual boot)

variable {input : HostReserve.VC.Input} {inv : Contract obs} {rest : Driver obs}
  {tags : WorkerTags}

def never : Continue := fun _ _ => False

theorem declines :
    fixed p f b allow Q never n o rs c st ↔
      HostReserve.VC.fixed Raw.machine p f b allow Q n o rs c st := by
  rw [fixed,splitRun,HostReserve.VC.fixed]
  cases hit : seek p f b o n c (attach st rs) with
  | none => rfl
  | some q =>
    obtain ⟨last,_,lt,path⟩ := found hit
    rw [(replay last lt path).2.2]
    simp [choose,accept,never,HostReserve.VC.accept]

theorem compatible :
    generate p f obs b allow Q never n c st ↔
      HostReserve.VC.generate Raw.machine p f obs b allow Q n c st := by
  rw [every,HostReserve.VC.every]
  exact forall_congr' fun _ => forall_congr' fun _ => declines

theorem conservative (h : HostReserve.VC.generate Raw.machine p f obs b allow Q n c st) :
    generate p f obs b allow Q J n c st := by
  rw [← compatible,every] at h
  rw [every]
  intro o rs
  specialize h o rs
  unfold fixed at h ⊢
  cases eq : eval p f b o n c (attach st rs) <;> rw [eq] at h <;> first | exact h | exact False.elim h

#print axioms compatible
#print axioms conservative

end Rules

end Dispatch

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
