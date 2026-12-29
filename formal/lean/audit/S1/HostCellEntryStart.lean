import HostCellEntryUniversal

/-! Start the generated obligations at the actual entry. There is
    no preselected oracle or tape and no proposed store or continuation.
    For an ordinary result recover the full execution and ownership. -/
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

structure Initial (p : Schema.Program) (input : HostReserve.VC.Input)
    (f : Func) (c : Raw.Config Raw.Window) (t : Store) : Prop where
  depth : 0 < input.budget.depth
  slot : p.fns[input.fid]? = some f
  control : Raw.beginAt Raw.machine p input.fid = some c
  arguments : Calls.prepare p f input.args = some t

theorem ready (h : Initial p input f c t) :
    start p (actual input o rs) =
      eval p f input.budget o input.fuel c (attach (boot input f t) rs) := by
  simp only [start,actual,Nat.ne_of_gt h.depth,ite_false,h.slot,h.control,h.arguments]
  rfl

theorem entry (h : Initial p input f c t) (dec : Raw.decodeAll bs = some p) :
    generate p f obs input.budget allow Q J input.fuel c (boot input f t) ↔
      ∀ o, ∀ rs : Machine.Tape obs, accept allow Q J (read bs (actual input o rs)) := by
  simp only [read,EchoLock.decodeExact,dec,ready h]
  exact every

abbrev AnswerOf (obs : Machine.Obs) := Answer Raw.Window (HostBox.Memory obs) Raw.Full.Value

def Restored (p : Schema.Program) (f : Func) (a : HostBox.Request obs)
    (answer : AnswerOf obs) : Prop :=
  ∃ c t, Boot p a f c t ∧
    Raw.Full.Correct Raw.machine (engine obs a.oracle) p f a.budget c (HostBox.start a f t) answer ∧
    a.next ≤ answer.memory.next ∧
    (answer.value.owners ++ Calls.engine.books answer.memory.host.calls).Nodup ∧
    ∃ issued, (HostBox.start a f t).stock = issued ++ answer.memory.stock ∧
      BoxOracle.grants a.oracle answer.memory.next = BoxOracle.grants a.oracle a.next + issued.length ∧
      (answer.value.owners ++ Calls.engine.books answer.memory.host.calls).Perm
        (Calls.seen (Calls.viewsOf f) 0 a.args ++ issued)

theorem restored {answer : AnswerOf obs} (h : Initial p input f c t)
    (dec : Raw.decodeAll bs = some p)
    (done : read bs (actual input o rs) = .ordinary (.success answer)) :
    Restored p f (actual input o rs) answer := by
  simp only [read,EchoLock.decodeExact,dec] at done
  have ran := (ordinary.mp done).2
  have ok : HostReserve.entry bs (actual input o rs) = .success answer := by
    rw [HostReserve.entry,dec];exact ran
  obtain ⟨_,g,z,y,decode,index,init,prepare,complete⟩ := HostReserve.fromBytes ok
  cases Option.some.inj (decode.symm.trans dec)
  cases Option.some.inj (index.symm.trans h.slot)
  exact ⟨z,y,⟨h.depth,index,init,prepare⟩,complete⟩

#print axioms entry
#print axioms restored

end Rules

end Dispatch

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
