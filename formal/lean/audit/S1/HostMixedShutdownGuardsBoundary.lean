import HostMixedShutdownGuardsLock
import HostMixedShutdownGuardsSeek

/-! A successful data walk to a checked boundary gives both the
    ordinary service search and the corresponding dispatch check.
    In particular, neither search fuel nor tick headroom is supplied
    by the caller. -/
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
    {e : Continuous.Counter}

theorem Ready.locked (ready : Ready p b s w) (slot : p.fns[7]? = some f)
    (hit : walk p f b n s w.ctrl w.data.host = some out)
    (early : before p b w.ctrl out.choices = true)
    (found : capture p w out = some lock) :
    Continuous.locate p b w = some (.lock n) ∧
    Continuous.inspect p b n w = some lock ∧ lock.request.id = 1 ∧
    ∀ charge, charge ≤ 23 → Ready p b out.samples (Continuous.back lock charge) := by
  obtain ⟨fuel,boundary⟩ := ready.search slot hit early
  refine ⟨?_,ready.inspect slot hit found⟩
  simp only [capture,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at found
  obtain ⟨_,_,found⟩ := found
  split at found <;> try contradiction
  rename_i cur rest here
  simp only [Option.bind_eq_some_iff,Prod.exists,Calls.guarded,Bool.and_eq_true,
    beq_iff_eq] at found
  obtain ⟨stmt,next,fetch,_,⟨id,site⟩,_⟩ := found
  have pc : place machine out.state.live.stack = 47 := by
    simp only [Full.place,here,fetch,Option.map_some,Option.getD_some]
    exact congrArg Stmt.site (EchoLock.siteExact site)
  rw [boundary,Continuous.find]
  simp [ready.clear hit,id,pc,guard]

def add (p : Schema.Program) (b : Budget) (w : Mutex.Start)
    (out : Prefix) : Option Continuous.Counter := do
  guard (w.ctrl.live.fid == 7 && EchoClose.accepts p)
  let some (.shared (.atomic 2)) := w.aux 2 | none
  let .block cur::_ := out.state.live.stack | none
  let (stmt,_) ← machine.fetch cur
  guard (out.state.live.fid == 7 && (w.aux 35).isNone &&
    (out.data.calls.live.store.locals[35]? == some Raw.Full.empty))
  let some .service := EchoCounter.recognize stmt | none
  let result := step machine p b {} out.state
  let .running := result.status | none
  guard (result.state.ticks == out.state.ticks+1)
  return ⟨Buffer.update w out.state out.data,result.state⟩

theorem Ready.added (ready : Ready p b s w) (slot : p.fns[7]? = some f)
    (hit : walk p f b n s w.ctrl w.data.host = some out)
    (early : before p b w.ctrl out.choices = true)
    (found : add p b w out = some e) :
    Continuous.locate p b w = some (.add n) ∧ Continuous.counter p b n w = some e := by
  obtain ⟨fuel,boundary⟩ := ready.search slot hit early
  have ran := (ready.path hit).1
  have free := ready.clear hit
  have valid := found
  simp only [add,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true,
    beq_iff_eq] at valid
  obtain ⟨_,⟨id,known⟩,valid⟩ := valid
  split at valid <;> try contradiction
  rename_i atom
  constructor
  · split at valid <;> try contradiction
    rename_i here
    simp only [Option.bind_eq_some_iff,Prod.exists,Calls.guarded] at valid
    obtain ⟨stmt,next,fetch,_,⟨⟨who,_⟩,_⟩,valid⟩ := valid
    split at valid <;> try contradiction
    rename_i atSite
    have same : stmt.site = 52 := by
      unfold EchoCounter.recognize at atSite
      split at atSite <;> first | contradiction | rfl
    have pc : place machine out.state.live.stack = 52 := by simp [Full.place,here,fetch,same]
    rw [boundary,Continuous.find]
    simp [free,who,pc,guard]
  simpa only [Continuous.counter,slot,ran,add,id,known,atom,free,Bool.not_false,
    beq_self_eq_true,Bool.and_true,Bool.true_and,Option.bind_eq_bind,
    Option.bind_some,guard,ite_true,pure] using found

#print axioms Ready.locked
#print axioms Ready.added
end Makoto.S1.Raw.EchoBudget.Guards
