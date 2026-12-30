import HostTaskReplyReady

/-! A copied socket operand at PC 61 cannot build or wrap a cell.
    The active listener therefore reaches the close and charge
    operation for every successful denial check. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
open Schema Raw.Full Mutex.Accept
open Mutex (Start)
open Constructor.Entry.Dispatch.Rules.Levels
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b worker : Raw.Budget} {q u c v : Start}
    {body : Raw.Block} {l : Raw.Loop} {outer : Raw.Window} {i n k : Nat}
    {j : Post.Task} {ops : List EchoShared.Op} {op : EchoShared.Op}
    {xs : List Nat} {level minimum slice : Nat}

open Constructor

theorem copied {fid site dst src : Nat}
    (call : current v = some ⟨fid,site,dst,.Copy src⟩) :
    Constructor.make p b v = none ∧ wrapper p b v = none := by
  constructor
  · cases made : Constructor.make p b v with
    | none => rfl
    | some d =>
      simp only [Constructor.make,call,Option.bind_eq_bind,Option.bind_some,
        Option.bind_eq_some_iff,Prod.exists,Calls.guarded,Option.pure_def,
        Option.some.injEq] at made
      obtain ⟨_,_,_,_,_,_,cell,ok,_⟩ := made
      obtain ⟨_,_,_,layout⟩ := (payload ok).layout
      cases kind : cell.kind <;> rw [kind] at layout
      · obtain ⟨_,_,_,arg,_⟩ := layout
        cases arg
      · obtain ⟨_,_,_,_,arg⟩ := layout
        cases arg
  · cases wrapped : wrapper p b v with
    | none => rfl
    | some x =>
      have proof := verified wrapped
      obtain ⟨_,_,_,_,_,arg,_⟩ := proof.call
      rw [← Option.some.inj (call.symm.trans proof.fetched)] at arg
      cases arg

theorem request {d : Again.Increment} {lim : Raw.Budget}
    (h : Resumed p lim u none v)
    (hit : denied p (time level minimum slice v) v = some d)
    (worker caller : Raw.Budget) (base : Mutex.Machine) (o : Heap.Oracle) :
    let driver := OptionStep.route p level minimum slice worker base .resuming
    (Constructor.machine p caller o driver).dispatch v =
      .atomic 2 3 (EchoCounter.op .failed d.resume) := by
  intro driver
  have pc := h.refused.1
  obtain ⟨_,_,_,_,_,cursor⟩ := h.cursor
  have site : current v = some ⟨28,61,40,.Copy 27⟩ := by
    unfold current
    rw [cursor]
    rfl
  have clear : sharedCopy v = false := by
    cases copy : sharedCopy v with
    | false => rfl
    | true => have := OptionStep.copiedSite copy; omega
  obtain ⟨made,wrap⟩ := copied (p := p) (b := caller) site
  simp only [Constructor.machine,Constructor.driver,Constructor.fallback,made,wrap]
  unfold driver
  rw [OptionStep.route,OptionStep.aside (by omega) (by omega) clear]
  simp [OptionStep.returning,finishAt,repeatAt,restore,shutdown,Again.atPC,pc,hit]

#print axioms copied
#print axioms request
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
