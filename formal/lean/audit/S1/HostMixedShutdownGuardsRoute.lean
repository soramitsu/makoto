import HostMixedShutdownGuardsBoundary
import HostMixedShutdownWorkerLatest

/-! A list gives the lengths of the ordinary pieces ending at
    successive locks. A final length leads to fetch-add. Every
    piece is replayed against the current data and the supplied
    lengths are discarded by the conclusion. -/
namespace Makoto.S1.Raw.EchoBudget.Guards
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Budget} {a : Advice}
    {i n k h j : Nat} {t : Tokens} {s : Watch} {op : Op}
    {c : Config Window} {cs : List Advice}
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
open Raw.Full Raw.Full.Goal

variable {m u v : Mem} {d : Config Window} {r : Watch}
variable {w : Mutex.Start} {out : Prefix} {lock : Continuous.Lock}
    {e : Continuous.Counter} {ns : List Nat}
open Continuous.Early (longest)

def route (p : Schema.Program) (f : Func) (b : Budget) (last : Nat) :
    List Nat → Watch → Mutex.Start → Option Continuous.Counter
  | [],s,w => do
    let out ← walk p f b last s w.ctrl w.data.host
    guard (before p b w.ctrl out.choices)
    add p b w out
  | i::ns,s,w => do
    let out ← walk p f b i s w.ctrl w.data.host
    guard (before p b w.ctrl out.choices)
    let lock ← capture p w out
    route p f b last ns out.samples (Continuous.back lock 23)

theorem Ready.longest (ready : Ready p b s w) (slot : p.fns[7]? = some f)
    (hit : route p f b n ns s w = some e) :
    Continuous.Early.longest p b ns.length w = some (e,ns.length) := by
  induction ns generalizing s w with
  | nil =>
    rw [route] at hit
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at hit
    obtain ⟨_,walked,_,early,found⟩ := hit
    obtain ⟨whereAt,step⟩ := ready.added slot walked early found
    rw [Continuous.Early.longest]
    simp [whereAt,step]
  | cons i ns ih =>
    rw [route] at hit
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at hit
    obtain ⟨_,walked,_,early,_,found,next⟩ := hit
    obtain ⟨whereAt,step,one,resumed⟩ := ready.locked slot walked early found
    have tail := ih (resumed 23 (Nat.le_refl _)) next
    rw [Continuous.Early.longest]
    simp [whereAt,step,one,tail,guard]

#print axioms Ready.longest
end Makoto.S1.Raw.EchoBudget.Guards
