import HostMixedCounterAdvance

/-! A checked option decision may use its own service allowance.
    After a grant, both mixed constructor turns use the request's
    actual budget, preserving every unfunded obligation. No agreement
    of the ambient driver with the option action is presumed. -/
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

namespace FirstWrap.Counter
open Offset.Alone
variable {j : Constructor.Request} {d₀ : Driver obs} {w : Schema.Func} {v₀ : Node obs}

theorem remaining (h : Context p req r x q addr cap) (ok : checked p = true)
    (id : req.fid = 10) (filled : Filled p r x y) (d : Driver obs)
    (room : (position r x q y).ticks+1 < req.budget.steps)
    (paid : (position r x q y).ticks+2+(if req.oracle req.next then 3 else 2) ≤
      b.steps)
    (mk : make p req.budget (node req r x q addr y) = some j) :
    let a := node req r x q addr y
    let m := machine p req.budget req.oracle d
    let u := publishedAt p req a j
    let v := start p req r x q addr y j
    let t := before p req r x q addr y j
    m.dispatch u = action p b u →
      (Runtime p req d (.handoff a) ↔
        (req.oracle req.next = true → Offset.Alone.Safe m (.running (resume p req v t)))) := by
  intro a m u v t take
  obtain ⟨_,_,shape⟩ := layoutOK h ok
  have switch := FirstWrap.remaining h shape.options id filled d room paid j mk take
  obtain ⟨_,seen,which,_⟩ := Decision.made h
    (FirstWrap.shape h (sites h shape.options).1).1 filled (by omega)
  cases Option.some.inj (seen.symm.trans mk)
  apply switch.trans
  exact forall_congr' fun _ => advance h shape seen which d

theorem paidBoth (h : Context p req r x q addr cap) (ok : checked p = true)
    (id : req.fid = 10) (filled : Filled p r x y) (d : Driver obs)
    (time : (position r x q y).ticks+2+3+1 < req.budget.steps)
    (paid : (position r x q y).ticks+2+(if req.oracle req.next then 3 else 2) ≤
      b.steps)
    (mk : make p req.budget (node req r x q addr y) = some j) :
    let a := node req r x q addr y
    let m := machine p req.budget req.oracle d
    let u := publishedAt p req a j
    let v := start p req r x q addr y j
    let t := before p req r x q addr y j
    m.dispatch u = action p b u →
      (Runtime p req d (.handoff a) ↔
        (req.oracle req.next = true → Offset.Alone.Safe m (.running (finish p req v t)))) := by
  intro a m u v t take
  have free : v.ctrl.ticks+1 < req.budget.steps := time
  have first : v.ctrl.ticks < req.budget.steps := by omega
  have eq : resume p req v t = finish p req v t := by simp only [resume,free,first,if_true]
  rw [← eq]
  exact remaining h ok id filled d (by omega) paid mk take

#print axioms remaining
#print axioms paidBoth
end FirstWrap.Counter
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
