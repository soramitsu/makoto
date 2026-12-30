import HostMixedShutdownGuardsOpened

/-! Start observing with the frame for the worker's saved closure.
    The first sample of the outer loop is fresh. The same invariant
    can be recovered after taking the specialized first receive. -/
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
variable {q z w : Mutex.Start} {g frame sender : Func} {decl : Out}
    {x y : Int} {body : EchoStart.Body} {sp : Span}
    {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {store : Full.Store}

def Ready (p : Schema.Program) (b : Budget) (s : Watch) (v : Mutex.Start) :=
  ∃ t, Bound s t ∧ Paid p b t (erase machine v.ctrl)

theorem activation [Meaning] (ok : checked p = true)
    (issued : Continuous.Duration.SharedEntry.Prefix p f g decl body worker x y z q w) :
    Ready p worker active w := by
  obtain ⟨⟨here,stack⟩,paid⟩ := entered ok issued
  obtain ⟨_,args,u,v,_,_,_,start,_⟩ := issued.transferred.carried.controls
  refine ⟨_,?_,paid⟩
  obtain ⟨depth,n,m,code,prev,_,_⟩ := paid
  simp only [erase,start,Child.after,eraseFrame,HostLive.EchoClosure.caller,
    Raw.start,machine,List.map_cons,List.map_nil,eraseCont,List.drop_zero] at code prev
  cases code with
  | block main tail =>
    cases tail
    cases prev with
    | push last remaining =>
      cases remaining
      cases last with
      | block closure rest =>
        cases rest
        exact ⟨.nil,.cons .nil .nil⟩

theorem opened [Meaning] (ok : checked p = true)
    (issued : Continuous.Duration.SharedEntry.Prefix p f g decl body worker x y z q w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (store : Full.Store) :
    Ready p worker first (Continuous.Duration.SharedEntry.opened w body x store) :=
  ⟨_,firstBound,openedPaid ok issued point store⟩

variable {out : Prefix}

theorem Ready.path (ready : Ready p b s w)
    (hit : walk p f b n s w.ctrl w.data.host = some out) :
    Continuous.run p f b n w.ctrl w.data.host = some (out.state,out.data) ∧
    ∃ t, Bound out.samples t ∧ Paid p b t (erase machine out.state) := by
  obtain ⟨_,bound,paid⟩ := ready
  exact (checkedPath bound hit).budget paid

theorem Ready.clear (ready : Ready p b s w)
    (hit : walk p f b n s w.ctrl w.data.host = some out) :
    Full.spent machine b out.state = false := by
  obtain ⟨_,_,_,paid⟩ := ready.path hit
  exact notSpent paid

#print axioms activation
#print axioms opened
#print axioms Ready.path
#print axioms Ready.clear
end Makoto.S1.Raw.EchoBudget.Guards
