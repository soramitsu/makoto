import HostMixedShutdownGuardsCredit

/-! At the checked location only read the traffic, handles and
    callback code. The prefix proof supplies the tick and depth
    guards of the scheduler, including the 23-tick continuation. -/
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

def capture (p : Schema.Program) (w : Mutex.Start) (out : Prefix) :
    Option Continuous.Lock := do
  guard (w.ctrl.live.fid == 7 && EchoLock.Record.recognized p)
  let .block cur::tail := out.state.live.stack | none
  let (stmt,next) ← machine.fetch cur
  guard (out.state.live.fid == 7 && EchoLock.site stmt)
  let q := Buffer.update w out.state out.data
  let request ← EchoLock.capture p stmt (Buffer.handles q)
  guard (request.id == 1)
  return ⟨q,request,EchoLock.suspended out.state next tail⟩

theorem Ready.inspect (ready : Ready p b s w) (slot : p.fns[7]? = some f)
    (hit : walk p f b n s w.ctrl w.data.host = some out)
    (found : capture p w out = some lock) :
    Continuous.inspect p b n w = some lock ∧ lock.request.id = 1 ∧
    ∀ charge, charge ≤ 23 → Ready p b out.samples (Continuous.back lock charge) := by
  obtain ⟨replay,_,bound,paid⟩ := ready.path hit
  simp only [capture,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Bool.and_eq_true,beq_iff_eq] at found
  obtain ⟨_,⟨who,code⟩,found⟩ := found
  split at found <;> try contradiction
  rename_i cur rest here
  simp only [Option.bind_eq_some_iff,Prod.exists,Calls.guarded,Option.some.injEq] at found
  obtain ⟨stmt,next,fetch,_,⟨id,known⟩,req,request,_,one,rfl⟩ := found
  have real := inspectPaid paid slot who code replay id here fetch (EchoLock.siteExact known) request
  exact ⟨real,one,fun _ small => ⟨_,bound,backPaid real paid small⟩⟩

#print axioms Ready.inspect
end Makoto.S1.Raw.EchoBudget.Guards
