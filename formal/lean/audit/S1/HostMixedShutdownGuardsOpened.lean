import HostMixedShutdownGuardsInterior

/-! Recover a usable token stack at the concrete opened worker
    cursor. No claim about the later payload behaviour is needed
    to account for the charged prefix through tick 22. -/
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

def active : Watch := ⟨[],[[]]⟩
def first : Watch := ⟨[.seen (.receive 0)],[[]]⟩
def afterFirst : Tokens := ⟨[999999],[[]]⟩

theorem firstBound : Bound first afterFirst :=
  ⟨.cons (Nat.le_refl _) .nil,.cons .nil .nil⟩

theorem openedPaid [Meaning] (ok : checked p = true)
    (issued : Continuous.Duration.SharedEntry.Prefix p f g decl body worker x y z q w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (store : Full.Store) :
    Paid p worker afterFirst
      (erase machine (Continuous.Duration.SharedEntry.opened w body x store).ctrl) := by
  obtain ⟨⟨here,stack⟩,paid⟩ := entered ok issued
  obtain ⟨_,args,u,v,_,_,_,start,_⟩ := issued.transferred.carried.controls
  obtain ⟨_,atLoop⟩ := point.loop
  obtain ⟨size,_⟩ := List.getElem?_eq_some_iff.mp atLoop
  have wide : 15 ≤ body.loop.body.length := by
    simp only [EchoStart.Loop.body,List.length_append,List.length_cons,List.length_nil]
    omega
  obtain ⟨depth,n,m,code,prev,room,frames⟩ := paid
  simp only [erase,start,Child.after,eraseFrame,HostLive.EchoClosure.caller,
    Raw.start,machine,List.map_cons,List.map_nil,eraseCont,List.drop_zero] at code prev room frames
  cases code with
  | block main tail =>
    cases tail
    obtain ⟨cost,held,low⟩ := innerBudget main wide
    cases prev with
    | push last remaining =>
      cases remaining
      cases last with
      | block closure rest =>
        cases rest
        simp only [Continuous.Duration.SharedEntry.opened,WorkerTurn.install,EchoStart.cursor,start]
        refine ⟨depth,cost,_,held,.push (.block closure .empty) .empty,?_,?_⟩
        · change 22 + cost + _ ≤ worker.steps
          omega
        exact frames

#print axioms firstBound
#print axioms openedPaid
end Makoto.S1.Raw.EchoBudget.Guards
