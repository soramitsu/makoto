import HostMixedListenIssued

/-! Read the shared allocation immediately following the constructor.
    Recover the actual next instruction and the empty option slot
    from the original listener frame after the Stats call. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap
open Offset.Alone
variable {p : Schema.Program} {obs : Machine.Obs} {g : Schema.Func}
    {req : HostBox.Request obs} {r : Sample obs} {x : Second obs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial obs} {j : Constructor.Request}

def isCall : Raw.Block → Bool
  | ⟨.Call (some 9) (.Fn 34) [.Value (.Move 8)] [],13,_⟩ :: _ => true
  | _ => false

def layoutOK (p : Schema.Program) (f g : Schema.Func) :=
  (f.body.any fun code => isCall (code.drop 10)) && g.body.isNone &&
    f.effects.contains .Alloc && EchoShared.localTypes f [(9,.Option (.Shared (.Mutex (.Refined 2))))] &&
    EchoShared.matchesRecord p 34 (.Mutex (.Refined 2)) (spelling g) .SharedTryNew

def checked (p : Schema.Program) :=
  verified p && p.fns[10]?.any fun f => p.fns[34]?.any fun g => layoutOK p f g

theorem shape (h : Context p req r x q addr cap) (ok : checked p = true) :
    verified p = true ∧ isCall q.rest = true ∧
    ∃ g, p.fns[34]? = some g ∧ layoutOK p r.parent g = true := by
  simp only [checked,h.first.shape.caller,Option.any_some,Option.any_eq_true,
    Bool.and_eq_true] at ok
  obtain ⟨valid,g,idx,pass⟩ := ok
  refine ⟨valid,?_,g,idx,pass⟩
  simp only [layoutOK,h.first.parent,h.second.tail,Option.any_some,Bool.and_eq_true] at pass
  have site := pass.1.1.1.1
  rw [Header.block,h.tail] at site
  exact site

theorem moved (h : Context p req r x q addr cap)
    (ok : make p req.budget (node req r x q addr y) = some j) :
    j.rest.locals[9]? = some empty := by
  apply (Constructor.prepared ok).clean
  change (payload r x addr y).locals[9]? = some empty
  have width : 30 < r.parent.locals.length :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (layout h.first
      (Bool.and_eq_true_iff.mp h.ready).1).2.1).1
  simp [payload,tested,stored,got,pair,result,port,before,Reader.receive,Reader.put,
    EchoReceive.put,prepared h.first.shape.ready,fresh,show 9 < r.parent.locals.length by omega]

theorem advances (h : Context p req r x q addr cap) (ok : verified p = true)
    (time : (position r x q y).ticks < req.budget.steps) :
    Constructor.next p req.budget (node req r x q addr y) =
      atMain r x q 10 ((position r x q y).ticks+1) := by
  obtain ⟨_,g,idx,pass⟩ := selected h ok
  have leaf : g.body = none := by
    simp only [target,Bool.and_eq_true,Option.isNone_iff_eq_none] at pass
    exact pass.1.1.1.1.1.1.2
  let n := (position r x q y).ticks
  have free : ¬ (n+1 > req.budget.steps) := by unfold n;omega
  have fetch : Raw.machine.fetch ⟨code r x q,9⟩ =
      some (⟨mutex,12,q.mutex⟩,⟨code r x q,10⟩) := rfl
  change (Raw.step Raw.machine p req.budget {} (atMain r x q 9 n)).state = atMain r x q 10 (n+1)
  simp only [Raw.step,atMain,Raw.dispatch,fetch,Raw.fetch,mutex,
    Raw.locking,Bool.false_and,Bool.false_eq_true,ite_false,free,Raw.plan,Raw.invoke,idx,leaf]
  rfl

#print axioms shape
#print axioms moved
#print axioms advances
end Reader.Limit.Decision.FirstWrap
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
