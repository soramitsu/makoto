import HostMixedWrapReady
import HostCellOptionCheck

/-! The option switch reads the wrapper result in the same frame.
    The two arm bodies and final move come from the checked listener.
    The data shape is preserved across both scheduler actions. -/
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

def acceptsOption (p : Schema.Program) :=
  checked p && p.entry == some 10 && EchoShared.declarations p &&
    (p.fns[10]?.any fun f => EchoShared.entryTypes f &&
      f.body.any fun xs => OptionStep.scan .mutex xs 11 && OptionStep.scan .atomic xs 15)

def publishedAt (p : Schema.Program) (req : HostBox.Request obs) (a : Node obs)
    (j : Constructor.Request) :=
  Constructor.result p req.budget (registered p req.budget a j 1) Constructor.Echo.mu req.oracle

theorem sites (h : Context p req r x q addr cap) (ok : acceptsOption p = true) :
    checked p = true ∧ p.entry = some 10 ∧ EchoShared.entryTypes r.parent = true ∧
      EchoShared.declarations p = true ∧ OptionStep.scan .mutex (code r x q) 11 = true ∧
      OptionStep.scan .atomic (code r x q) 15 = true := by
  have exactBody : Limit.body r x = code r x q := by
    have kind := (Limit.site h.first h.ready h.second).2
    simp only [Limit.body,Header.block,code,h.tail,← kind]
    cases x.header.next
    rfl
  have eq : r.parent.body = some (code r x q) := by rw [← exactBody,h.first.parent,h.second.tail]; rfl
  simp only [acceptsOption,Bool.and_eq_true,beq_iff_eq,h.first.shape.caller,Option.any_some,eq] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,ok.2.1,ok.1.2,ok.2.2⟩

theorem loaded (h : Context p req r x q addr cap) (ok : acceptsOption p = true)
    (filled : Filled p r x y) (made : make p req.budget (node req r x q addr y) = some j) :
    OptionStep.Loaded p (publishedAt p req (node req r x q addr y) j) := by
  obtain ⟨_,entry,types,decl,_⟩ := sites h ok
  have mk := Constructor.prepared made
  have same : j.rest = EchoReceive.put (payload r x addr y) 7 empty := by
    obtain ⟨_,call,place,_⟩ := Decision.made h (shape h (sites h ok).1).1 filled (by
      obtain ⟨_,_,called,_⟩ := mk.source
      exact called.room)
    have which := Option.some.inj (call.symm.trans made)
    subst j
    have read := mk.read
    rw [place] at read
    exact (Prod.mk.inj (Option.some.inj (read.symm.trans (Decision.moved h filled).1))).2
  refine ⟨⟨r.parent,h.first.shape.caller,entry,types,decl⟩,rfl,⟨rfl,rfl,rfl,?_⟩,mk.shape⟩
  change j.rest.tickets = []
  rw [same]
  rfl

theorem positionAfter (h : Context p req r x q addr cap) (ok : checked p = true)
    (time : (position r x q y).ticks + 1 < req.budget.steps) (j : Constructor.Request) :
    (publishedAt p req (node req r x q addr y) j).ctrl =
      OptionStep.frame (code r x q) 11 ((position r x q y).ticks+2) := by
  obtain ⟨valid,read,g,slot,pass⟩ := shape h ok
  have body : g.body = none := by
    simp only [layoutOK,Bool.and_eq_true,Option.isNone_iff_eq_none] at pass
    exact pass.1.1.1.2
  let n := (position r x q y).ticks
  let u := registered p req.budget (node req r x q addr y) j 1
  have initial : u.ctrl = atMain r x q 10 (n+1) := advances h valid (by omega)
  have free : ¬ n+1+1 > req.budget.steps := by unfold n;omega
  change (Raw.step Raw.machine p req.budget {} u.ctrl).state = _
  rw [initial]
  unfold isCall at read
  split at read <;> try contradiction
  rename_i form
  simp only [atMain,code,Plan.body,form,Raw.step,Raw.dispatch,Raw.machine,Raw.advance,
    List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,Raw.fetch,
    Raw.locking,Bool.false_and,Bool.false_eq_true,ite_false,free,Raw.plan,Raw.invoke,slot,body]
  rfl

#print axioms sites
#print axioms loaded
#print axioms positionAfter
end Reader.Limit.Decision.FirstWrap
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
