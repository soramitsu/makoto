import HostCellParserFrame

/-! Apply the frame proof to the actual suspended caller. On return the
    scalar result is assigned to the worker's local 22. Its shared
    handles and the host state are restored from the parked activation. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Parser
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open Positive (used prefixBytes)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def context (w : Start) (b : EchoStart.Body) (inner : EchoHandoff.Inner) (t : Store) : Context :=
  ⟨Positive.pending b inner,w.ctrl.saved,
    {w.data.host.calls.live with store := EchoFrameCall.awaitFrame t (used w)},
    w.data.host.calls.saved,w.data.host.calls.input,Host.charge WorkerTurn.dataSite.call.op w.data.host.world,
    HostLive.Machine.tail w.data.host.tape⟩

def length (w : Start) := EchoFrameInput.expected (prefixBytes w) 4096
def returned (w : Start) (t : Store) := EchoFrameCall.returned t (used w) (length w)

def check (p : Schema.Program) : Bool :=
  p.fns[20]?.any fun f => f.body.any (localBody p f)

def execute (p : Schema.Program) (q : Positive.Suspended) : Option Result := do
  let f ← p.fns[20]?
  run p f (Raw.rank root.budget q.active.ctrl + 1) q.active.ctrl q.active.data.host

variable {p : Schema.Program} {f frame : Func} {z child w : Start} {q : Positive.Suspended}
    {b : EchoStart.Body} {inner : EchoHandoff.Inner} {code : Raw.Block} {t : Store}
    {bs : List UInt8}

theorem nested (same : ∀ v, Raw.Represents bs v ↔ v = p)
    (ok : EchoFrameInput.verified bs = true) (localOK : check p = true)
    (d : Child.Dispatch p f b z root.budget cells 1 0 child w)
    (read : Positive.Read w t) (entry : Positive.Entry p w b frame inner code t q) :
    ∃ r, execute p q = some r ∧ Valid (context w b inner t) (returned w t) r := by
  obtain ⟨len,bytes,_,width,_⟩ := Positive.bytes read
  have size : (prefixBytes w).length < 2^64 := by omega
  have views : w.data.host.calls.live.views = [] := by rw [d.service]
  have clear : EchoFrameCall.Clear (EchoFrameCall.awaitFrame t (used w)) := by
    simpa only [Nat.zero_add,used] using read.start.lent.1
  have resume : Calls.resume (context w b inner t).worker (some 22) []
      (number (length w) .Usize) = some (returned w t) := by
    simp [context,returned,EchoFrameCall.returned,Calls.resume,Calls.restore,Calls.result,views,guard,
      clear.set (by decide : 22 ≤ 32) (EchoReceive.numberLive ..)]
  simp only [check,entry.slot,Option.any_some,entry.body] at localOK
  have done := certified same ok entry.slot entry.body localOK bytes size resume
  have hit : (prefixBytes w).take (used w) = prefixBytes w := List.take_of_length_le (by omega)
  simp only [execute,entry.slot,Option.bind_eq_bind,Option.bind_some,entry.exactly,
    Positive.parser,Positive.park,EchoFrameCall.toFrame,EchoFrameCall.descend,hit,d.space]
  exact done

def restore (q : Positive.Suspended) (c : Cursor) (m : WorkerTurn.Mem) : Start :=
  ⟨c,{q.active.data with host := m},q.saved⟩

def action (p : Schema.Program) (q : Positive.Suspended) : Act :=
  match execute p q with
  | some (.returned c m) => .next (restore q c m)
  | some (.limit ..) => .fault .limit
  | none => .fault .invalid

structure Restored (w : Start) (b : EchoStart.Body) (inner : EchoHandoff.Inner)
    (t : Store) (v : Start) : Prop where
  worker : v.ctrl.live = Positive.pending b inner
  closure : v.ctrl.saved = w.ctrl.saved
  ticks : 27 < v.ctrl.ticks ∧ v.ctrl.ticks ≤ 64
  host : v.data.host = back (context w b inner t) (returned w t)
  handles : v.aux = Child.rights cells.mu cells.atom
  stock : v.data.stock = w.data.stock ∧ v.data.next = w.data.next
  answer : (store v).locals[22]? = some (number (length w) .Usize)
  apart : Separate v

def Outcome (p : Schema.Program) (w : Start) (b : EchoStart.Body) (inner : EchoHandoff.Inner)
    (t : Store) (q : Positive.Suspended) : Prop :=
  (action p q = .fault .limit ∧ ∃ c m, execute p q = some (.limit c m) ∧
    Valid (context w b inner t) (returned w t) (.limit c m)) ∨
  ∃ v, action p q = .next v ∧ Restored w b inner t v

theorem resumes (same : ∀ v, Raw.Represents bs v ↔ v = p)
    (ok : EchoFrameInput.verified bs = true) (localOK : check p = true)
    (d : Child.Dispatch p f b z root.budget cells 1 0 child w)
    (read : Positive.Read w t) (entry : Positive.Entry p w b frame inner code t q) :
    Outcome p w b inner t q := by
  obtain ⟨r,done,valid⟩ := nested same ok localOK d read entry
  cases r with
  | limit c m => exact .inl ⟨by rw [action,done],c,m,done,valid⟩
  | returned c m =>
    obtain ⟨caller,below,lo,hi,rfl⟩ := valid
    have clear : EchoFrameCall.Clear (EchoFrameCall.awaitFrame t (used w)) := by
      simpa only [Nat.zero_add,used] using read.start.lent.1
    refine .inr ⟨restore q c (back (context w b inner t) (returned w t)),
      by simp [action,done],caller,below,⟨lo,hi⟩,rfl,entry.handles,
      entry.stock,clear.atSlot (by decide : 22 ≤ 32) _,?_⟩
    intro i found
    have old := entry.clear i found
    have ne : 22 ≠ i := by
      rintro rfl
      change (q.saved 22).isSome = true at found
      rw [entry.handles] at found
      contradiction
    exact (EchoReceive.putOther ne).trans old

#print axioms nested
#print axioms resumes
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Parser
