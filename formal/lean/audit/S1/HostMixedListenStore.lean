import HostMixedListenPlan

/-! Preserve the actual signed listener result, its comparison with
    zero and all ordinary fields through the conditional. The resulting
    store remains clean on both branches. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader
variable {p : Schema.Program} {obs : Machine.Obs} {f g : Schema.Func}
    {b u : Raw.Budget} {c z : Raw.Config Raw.Window}
    {s : Machine.Memory obs} {o : Heap.Oracle} {n k : Nat}
    {up : Calls.Nest.Parent} {m : Calls.State}
    {d : Machine.Change obs} {out : Machine.Nest.AnswerOf Raw.Window obs}

namespace Limit
variable {bs : List UInt8} {req : HostBox.Request obs} {r : Sample obs}

namespace Decision
open EchoParent (FailureSpans listenSite status)
open EchoReceive (putOther numberLive numberFree bitLive bitFree)
variable {x : Second obs} {s₀ : Store} {fd : Int} {i : Nat} {t : Schema.Ty}
    {v : Raw.Full.Value}
variable {q : Plan} {addr : Int} {cap : Nat}

structure Context (p : Schema.Program) (req : HostBox.Request obs) (r : Sample obs)
    (x : Second obs) (q : Plan) (addr : Int) (cap : Nat) : Prop extends Shape p r x q where
  first : Ran p req r
  second : Parsed p r x
  frame : EchoParent.Configured (pair r x.answer) addr cap

theorem witnesses (h : Ran p req r) (ran : Parsed p r x) (ok : checks p = true) :
    ∃ q addr cap, Context p req r x q addr cap := by
  obtain ⟨q,shape⟩ := inspected h ran ok
  obtain ⟨port,limit,frame⟩ := configuredAt h (Bool.and_eq_true_iff.mp shape.ready).1 ran
  exact ⟨q,port,limit,shape,h,ran,frame⟩

def descriptor (x : Second obs) (addr : Int) := status x.answer.memory.tape (listenSite addr)

def got (r : Sample obs) (x : Second obs) (addr : Int) :=
  EchoReceive.put (pair r x.answer) 4 (number (descriptor x addr) .I64)

def stored (r : Sample obs) (x : Second obs) (addr : Int) :=
  EchoReceive.put (got r x addr) 5 (number (descriptor x addr) .I64)

def tested (r : Sample obs) (x : Second obs) (addr : Int) :=
  EchoReceive.put (stored r x addr) 6 (bit (decide (descriptor x addr < 0)))

def updated (r : Sample obs) (x : Second obs) (s : Store) :=
  EchoParent.action (receive r x) s (Host.charge .listen x.answer.memory.world)
    (Machine.tail x.answer.memory.tape)

def memory (req : HostBox.Request obs) (r : Sample obs) (x : Second obs) (addr : Int) :=
  parent req r (updated r x (tested r x addr))

theorem Context.plain (h : Context p req r x q addr cap) : Reader.plain p = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (layout h.first
      (Bool.and_eq_true_iff.mp h.ready).1).1).1).1

theorem Context.caller (h : Context p req r x q addr cap) :
    EchoParent.Caller p r.parent (receive r x) := ⟨h.first.shape.caller,rfl,rfl⟩

theorem Context.clean (h : Context p req r x q addr cap) :
    EchoParent.Clean (got r x addr) ∧ EchoParent.Clean (stored r x addr) ∧
    EchoParent.Clean (tested r x addr) := by
  have a : EchoParent.Clean (got r x addr) := h.frame.toClean.write 4 (EchoReceive.numberFree ..)
  have b : EchoParent.Clean (stored r x addr) := a.write 5 (EchoReceive.numberFree ..)
  exact ⟨a,b,b.write 6 (bitFree _)⟩

theorem Context.typed (h : Context p req r x q addr cap) :
    Raw.Full.typed p r.parent (got r x addr) = true ∧
    Raw.Full.typed p r.parent (stored r x addr) = true ∧
    Raw.Full.typed p r.parent (tested r x addr) = true := by
  have localTypes := (layout h.first (Bool.and_eq_true_iff.mp h.ready).1).2.1
  have input := (typedSlots h.first localTypes h.second.word).2.2
  have decl := h.fields
  simp only [fields,Bool.and_eq_true] at decl
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,_⟩,_⟩ := decl
  have signed : Raw.Full.fits p true 64 (.Int .I64) (number (descriptor x addr) .I64) = true :=
    EchoParent.signed _ _
  have t4 := assigned input a signed
  have t5 := assigned t4 b signed
  exact ⟨t4,t5,assigned t5 c rfl⟩

theorem Context.shaped (h : Context p req r x q addr cap)
    (ok : Raw.Full.typed p r.parent s₀ = true) : Calls.shape p (updated r x s₀).calls = true := by
  simp only [Calls.shape,Calls.State.acts,updated,EchoParent.action,Machine.put,
    receive,List.all_cons,h.first.shape.caller]
  exact Bool.and_eq_true_iff.mpr ⟨ok,rfl⟩

theorem effects (h : Context p req r x q addr cap) :
    Machine.perform p (configured r x) x.header.next.kind =
        .ok {data := updated r x (got r x addr)} ∧
    Machine.perform p (updated r x (got r x addr)) copy =
        .ok {data := updated r x (stored r x addr)} ∧
    Machine.perform p (updated r x (stored r x addr)) compare =
        .ok {data := updated r x (tested r x addr)} ∧
    Machine.perform p (updated r x (tested r x addr)) (branch q.failed) =
        .ok {data := updated r x (tested r x addr),advice :=
          {condition := decide (descriptor x addr < 0)}} := by
  obtain ⟨listen,kind⟩ := site h.first h.ready h.second
  have prep := EchoParent.listenReady listen h.frame.portWord h.frame.valid
    h.frame.listen h.frame.tickets
  rw [← kind] at prep
  obtain ⟨clean4,clean5,_⟩ := h.clean
  have a : (got r x addr).locals[4]? = some (number (descriptor x addr) .I64) :=
    h.frame.toClean.atSlot (by decide) _
  have b : (stored r x addr).locals[5]? = some (number (descriptor x addr) .I64) :=
    clean4.atSlot (by decide) _
  have c : (tested r x addr).locals[6]? = some (bit (decide (descriptor x addr < 0))) :=
    clean5.atSlot (by decide) _
  exact ⟨EchoParent.hostStep h.caller prep rfl h.frame.tickets _ _,
    EchoParent.useStep h.caller clean4 (by decide) a (numberLive ..),
    EchoParent.bindStep h.caller clean5 (by decide) (EchoParent.negativeTest b) (bitLive _),
    EchoParent.branchStep h.caller c _ _⟩

#print axioms witnesses
#print axioms Context.plain
#print axioms Context.caller
#print axioms Context.clean
#print axioms Context.typed
#print axioms Context.shaped
#print axioms effects
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
