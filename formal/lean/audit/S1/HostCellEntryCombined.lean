import HostCellEntryDispatch

/-! Route a decoded request to an ordinary result or to its actual
    synchronization state. The ordinary machine covers all requests
    on which there is no constructor. No error is silently discarded. -/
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

def start (p : Schema.Program) (a : HostBox.Request obs) : Result obs :=
  if a.budget.depth = 0 then .ordinary (.rejected .limit 0 0) else
  match p.fns[a.fid]?,Raw.beginAt Raw.machine p a.fid with
  | some f,some c =>
    match Calls.prepare p f a.args with
    | some t => eval p f a.budget a.oracle a.fuel c (HostBox.start a f t)
    | none => .ordinary (.rejected .invalid 0 0)
  | _,_ => .ordinary (.rejected .invalid 0 0)

def read (bs : List UInt8) (a : HostBox.Request obs) : Result obs :=
  match EchoLock.decode bs with
  | some p => start p a
  | none => .ordinary (.rejected .invalid 0 0)

theorem splitEntry : start p a = choose (enter p a) (HostReserve.enter p a) := by
  by_cases zero : a.budget.depth = 0
  · simp [start,enter,HostReserve.enter,zero,guard,choose]
    rfl
  have ready : 0 < a.budget.depth := by omega
  simp only [start,enter,HostReserve.enter,zero,ite_false,ready,decide_true,guard,ite_true,
    Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  cases p.fns[a.fid]? with
  | none => rfl
  | some f =>
    cases Raw.beginAt Raw.machine p a.fid with
    | none => rfl
    | some c =>
      simp only [Option.bind_some]
      cases Calls.prepare p f a.args with
      | none => rfl
      | some t => exact splitRun

theorem splitRead (dec : Raw.decodeAll bs = some p) :
    read bs a = choose (enter p a) (HostReserve.entry bs a) := by
  simp only [read,EchoLock.decodeExact,dec,splitEntry,HostReserve.entry]

theorem handoff : start p a = .handoff q ↔ ∃ f c t, Opening p a q f c t := by
  rw [splitEntry,← open_iff]
  cases enter p a <;> simp [choose]

theorem ordinary : start p a = .ordinary out ↔
    enter p a = none ∧ HostReserve.enter p a = out := by
  rw [splitEntry]
  cases enter p a <;> simp [choose]

theorem givenUp {why : Raw.Full.Fault} {site ticks : Nat}
    (failed : HostReserve.enter p a = .rejected why site ticks) (other : why ≠ .invalid) :
    start p a = .ordinary (.rejected why site ticks) := by
  refine ordinary.mpr ⟨?_,failed⟩
  cases eq : enter p a with
  | none => rfl
  | some z =>
    obtain ⟨_,_,_,h⟩ := open_iff.mp eq
    rw [h.issued.2.2] at failed
    cases failed
    contradiction

theorem returned {answer : Answer Raw.Window (HostBox.Memory obs) Raw.Full.Value}
    (done : HostReserve.enter p a = .success answer) : start p a = .ordinary (.success answer) :=
  ordinary.mpr ⟨Transcript.noBoundary (by rw [done]; rfl),done⟩

#print axioms splitEntry
#print axioms splitRead
#print axioms handoff
#print axioms ordinary
#print axioms givenUp
#print axioms returned

end Dispatch

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
