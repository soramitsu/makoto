import HostWorkerSharedParserReturn

/-! Close the parser call at the fixed 64-tick, three-frame clock.
    The result is a returned length or a limit, without assuming a
    successful call. A cut does not discharge the scheduler duty. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs root)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

open Positive (Suspended park pending)
variable {p : Schema.Program} {f g frame sender : Func} {decl : Out}
    {x y : Int} {z q w : Start} {t : Store} {body : EchoStart.Body}
    {inner : EchoHandoff.Inner} {code : Raw.Block} {bs : List UInt8} {s : Suspended}

theorem checkedCall [Meaning] (same : ∀ v, Raw.Represents bs v ↔ v = p)
    (verified : EchoFrameInput.verified bs = true) (localOK : Parser.check p = true)
    (prefixRun : Prefix p f g decl body root.budget x y z q w)
    (parsing : Parsing p root.budget x y q w body frame inner code t) :
    ∃ s, parse p root.budget q = some s ∧ Outcome p w x body inner t s := by
  have paid : 27 ≤ root.budget.steps ∧ 2 < root.budget.depth := by decide
  obtain ⟨s,call⟩ := Option.isSome_iff_exists.mp (parsing.exactBudget.mpr paid)
  have entry := ((parsing.result s).mp call).2.2
  exact ⟨s,call,resumeParser same verified localOK prefixRun.transferred.carried parsing.read entry⟩

theorem returnFromBytes [Meaning] (ok : inspect bs = some p)
    (checked : frameChecked p = true) (verified : EchoFrameInput.verified bs = true)
    (localOK : Parser.check p = true) (z : Start)
    (pos : 0 < x) (signed : Raw.Data.inRange .I64 x = true) (waiter : y = 0 ∨ y = 1)
    (yes : 0 < (z.data.host.tape 0 (request x)).val.status) :
    (∀ other, Raw.Represents bs other ↔ other = p) ∧
    ∃ f decl g body q w frame inner code t s,
      Prefix p f g decl body root.budget x y z q w ∧
      Parsing p root.budget x y q w body frame inner code t ∧
      parse p root.budget q = some s ∧ Outcome p w x body inner t s := by
  obtain ⟨same,f,decl,g,body,q,w,frame,inner,code,t,path,parsed⟩ :=
    parserFromBytes (b := root.budget) ok checked (by decide) (by decide) z pos signed waiter yes
  obtain ⟨s,go,done⟩ := checkedCall same verified localOK path parsed
  exact ⟨same,_,_,_,_,_,_,_,_,_,_,s,path,parsed,go,done⟩

#print axioms checkedCall
#print axioms returnFromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
