import HostCellAfterControl

/-! Use the length and return count actually installed in the worker
    to choose the number of transitions. The suspended rights stay
    separate from ordinary memory throughout the update. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Config Mem)
open EchoWriteback (countOps countPath failure addition short)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

open Worker (IOState)

def resume (a : Start) (c : Config) (m : Mem) : Start := ⟨c,{a.data with host := m},a.aux⟩

def execute (p : Schema.Program) (a : Start) : Option Complete.Result := do
  let f ← p.fns[7]?
  let k ← ((store a).locals[23]?).bind Calls.word
  let sent ← ((store a).locals[27]?).bind Calls.word
  Complete.run p f (turns (decide (sent < k))) a.ctrl a.data.host

def action (p : Schema.Program) (r : Positive.Suspended) : Act :=
  match Nested.action p r with
  | .next a => match execute p a with
    | some (.done c m) => .next (resume a c m)
    | some (.cutoff ..) => .fault .limit
    | none => .fault .invalid
  | other => other

structure Held (w : Start) (z : IOState emptyObs) (a : Start) : Prop where
  parents : a.ctrl.saved = w.ctrl.saved
  calls : a.data.host.calls.saved = w.data.host.calls.saved
  world : a.data.host.world = z.world
  tape : a.data.host.tape = z.tape
  handles : a.aux = Child.rights cells.mu cells.atom
  stock : a.data.stock = w.data.stock ∧ a.data.next = w.data.next
  separate : Separate a

variable {p : Schema.Program} {f sender : Func} {body : EchoStart.Body} {inner : EchoHandoff.Inner}
    {w v a : Start} {q r : Positive.Suspended} {code : Raw.Block} {s t prior : Store}
    {record : Raw.Full.Value} {sent : Nat} {z : IOState emptyObs} {c : Config} {m : Mem}

theorem shared {i : Nat} (held : (Child.rights cells.mu cells.atom i).isSome = true) :
    i = 1 ∨ i = 2 := by
  unfold Child.rights at held
  split at held <;> simp_all

theorem preserved (h : Held w z a) (same : Stable a.data.host m) (below : c.saved = a.ctrl.saved) :
    Held w z (resume a c m) := by
  obtain ⟨s,rfl,low⟩ := same
  refine ⟨below.trans h.parents,h.calls,h.world,h.tape,h.handles,h.stock,?_⟩
  intro i held
  change (a.aux i).isSome = true at held
  have old := h.separate i held
  rw [h.handles] at held
  rcases shared held with rfl|rfl
  · exact low.1.trans old
  · exact low.2.trans old

theorem restored (entry : Complete.Entry p w v body inner sender code t prior r)
    (back : Parser.Restored w body inner t v)
    (memory : r.active.data.host = Complete.send w v sender s)
    (saved : c.saved = v.ctrl.saved) (record : Raw.Full.Value) (sent : Nat) (z : IOState emptyObs) :
    Held w z (Parser.restore r c (Nested.returned v s record sent z)) := by
  have data := entry.callers
  rw [memory] at data
  have prev : EchoReceive.put s 26 Raw.Full.empty = EchoReceive.put prior 26 Raw.Full.empty :=
    congrArg Calls.Act.store (List.cons.inj data).1
  refine ⟨saved.trans back.closure,?_,rfl,rfl,entry.handles,entry.stock,?_⟩
  · change v.data.host.calls.saved = w.data.host.calls.saved
    rw [back.host]; rfl
  · intro i kept
    change (r.saved i).isSome = true at kept
    have old := entry.free i kept
    rw [entry.handles] at kept
    have lo : i < 3 := by rcases shared kept with rfl|rfl <;> decide
    change (EchoFrameCall.restored s record sent).locals[i]? = some _
    rw [EchoFrameCall.restored,EchoReceive.putOther (by omega : 27 ≠ i),
      EchoReceive.putOther (by omega : 26 ≠ i),prev]
    exact old

theorem runAt {k u : Nat} {xs : List Int}
    (worker : p.fns[7]? = some f)
    (data : EchoWriteback.Entry (store a) xs u k sent 0) :
    execute p a = Complete.run p f (turns (decide (sent < k))) a.ctrl a.data.host := by
  simp [execute,worker,data.frame,data.result,Calls.word,number]

#print axioms preserved
#print axioms restored
#print axioms runAt
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After
