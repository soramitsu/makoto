import HostMixedListenArrival

/-! Slot twenty-four is the first mutex constructor. Verify its
    declared payload and destination, the actual move and the
    post-move frame required by the synchronization boundary. -/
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
variable {y : Trial obs}

def target (p : Schema.Program) (f g : Schema.Func) :=
  g.name.modName == "@builtin" && g.requires.isEmpty &&
    g.body.isNone && (Calls.opOf g).isNone && !Machine.marked p mutex &&
    (f.locals[8]?.any (fun d => !d.ghost && decide (d.ty = .Mutex (.Refined 2)))) &&
    EchoShared.maker .MutexNew (.Refined 2) (.Mutex (.Refined 2)) g &&
    EchoShared.localTypes f [(7,.Refined 2)] && StatsRefinement.accepts p 2 (EchoLock.stats 0 0)

def verified (p : Schema.Program) :=
  statsChecks p && p.fns[10]?.any fun f => p.fns[24]?.any fun g => target p f g

def instruction : Constructor.Site := ⟨24,12,8,.Move 7⟩

theorem selected (h : Context p req r x q addr cap) (ok : verified p = true) :
    statsChecks p = true ∧ ∃ g, p.fns[24]? = some g ∧ target p r.parent g = true := by
  simp only [verified,h.first.shape.caller,Option.any_some,Option.any_eq_true,
    Bool.and_eq_true] at ok
  exact ok

theorem accepted (_h : Context p req r x q addr cap) (ok : target p r.parent g = true)
    (y : Trial obs) :
    Constructor.accepts p (node req r x q addr y) r.parent g instruction
      (EchoLock.stats 0 0) = some ⟨.mutex,2,EchoLock.stats 0 0⟩ := by
  simp only [target,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨name,pre⟩,_⟩,_⟩,_⟩,d,slot,ghost,type⟩,mk⟩,source⟩,tested⟩ := ok
  have free : (EchoLock.stats 0 0).owners = [] := by
    simp [EchoLock.stats,Raw.Full.Value.owners,Raw.Full.Kind.owns,number]
  simp only [Constructor.accepts,instruction,name,pre,free,List.isEmpty_nil,slot,ghost,type,
    mk,source,tested,Bool.and_self,guard,ite_true,Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  rfl

theorem made (h : Context p req r x q addr cap) (ok : verified p = true)
    (ran : Filled p r x y) (time : (position r x q y).ticks < req.budget.steps) :
    ∃ request, make p req.budget (node req r x q addr y) = some request ∧
      request.atSite = instruction ∧ request.cell = ⟨.mutex,2,EchoLock.stats 0 0⟩ := by
  obtain ⟨guarded,g,slot,test⟩ := selected h ok
  have value := accepted h test y
  have body : g.body = none := by
    simp only [target,Bool.and_eq_true,Option.isNone_iff_eq_none] at test
    exact test.1.1.1.1.1.1.2
  let a := node req r x q addr y
  have current : Constructor.current a = some instruction := rfl
  have hole : CellStep.hole a 8 = true := by
    change ((payload r x addr y).locals[8]? == some empty && true) = true
    rw [emptyDestination h]
    simp
  have data : Calls.shape p a.data.host.calls = true := (delivery h guarded ran).2
  have attrs : caller p req.budget a instruction = some (r.parent,g) := by
    have idx : p.fns[a.ctrl.live.fid]? = some r.parent := h.first.shape.caller
    have deep : 0 < req.budget.depth := by rw [h.first.depth]; omega
    have good : a.ctrl.ticks < req.budget.steps := time
    simp only [caller,idx,instruction,slot,Option.bind_eq_bind,Option.bind_some,
      good,decide_true,body,Option.isNone_none,h.first.shape.parent,data,hole]
    change (do
      guard (true && 0 < req.budget.depth && (10 : Nat) == 10 && true && (0 : Nat) == 0 &&
        !([] : List Nat).contains 8 && 0 ≤ 8 && true && true)
      return (r.parent,g) : Option (Schema.Func × Schema.Func)) = _
    simp [deep,guard]
  obtain ⟨move,shape⟩ := moved h ran
  have read : readOperand (CellStep.store a) instruction.arg =
      some (EchoLock.stats 0 0,EchoReceive.put (payload r x addr y) 7 empty) := move
  have final : Calls.shape p (Machine.put a.data.host.calls
      (EchoReceive.put (payload r x addr y) 7 empty)) = true := by
    change Calls.shape p (Machine.put (restoredState r x addr y)
      (EchoReceive.put (payload r x addr y) 7 empty)) = true
    simp [Calls.shape,Calls.State.acts,Machine.put,restoredState,h.first.shape.caller,shape]
  change Constructor.accepts p a r.parent g instruction _ = _ at value
  change ∃ request, make p req.budget a = some request ∧ _
  simp only [make,current,attrs,read,value,final,guard,ite_true,Option.bind_eq_bind,
    Option.pure_def,Option.bind_some]
  exact ⟨_,rfl,rfl,rfl⟩

#print axioms selected
#print axioms accepted
#print axioms made
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
