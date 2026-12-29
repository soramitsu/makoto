import HostCellConstructorPair
import HostCellSetup

/-! Compare the generic constructor step at the actual Echo cursor
    with the specialized option continuations. The ordinary caller
    state comes from the decoded program, including the value moved
    into the first mutex. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
open Schema Raw.Full SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

namespace Echo
open HostReserve.VC.Package.Echo.Parent
open Mutex (Start Chain)

def first (s : Chain) : Request :=
  ⟨⟨24,12,8,.Move 7⟩,⟨.mutex,2,s.first.change.value⟩,store s.first.change.after⟩
def mu : Wrap := ⟨⟨34,13,9,.Move 8⟩,8,Mutex.handle 1⟩
def counter (q : Start) : Request :=
  ⟨⟨23,18,13,.Const (.Int "0" .U64)⟩,⟨.atomic,3,EchoCounter.word 0⟩,store q⟩
def word : Wrap := ⟨⟨33,19,14,.Move 13⟩,13,EchoShared.counter 2 3⟩

def check (p : Schema.Program) (s : Chain) : Bool :=
  ((make p root.budget s.first.before).any fun d => match d with
    | ⟨⟨24,12,8,.Move 7⟩,⟨.mutex,2,_⟩,_⟩ => true
    | _ => false) &&
  ((wrapper p root.budget (Mutex.created s.first.change 1)).any fun x => match x with
    | ⟨⟨34,13,9,.Move 8⟩,8,⟨1,.mutex,2⟩⟩ => true
    | _ => false) &&
  (current (s.first.sent grant)).isNone &&
  ((make p root.budget (s.mid grant)).any fun d => match d with
    | ⟨⟨23,18,13,.Const (.Int "0" .U64)⟩,⟨.atomic,3,_⟩,_⟩ => true
    | _ => false) &&
  ((wrapper p root.budget (register (s.mid grant) s.ctrl 2)).any fun x => match x with
    | ⟨⟨33,19,14,.Move 13⟩,13,⟨2,.atomic,3⟩⟩ => true
    | _ => false) &&
  (current (s.sent grant)).isNone

variable {p : Schema.Program} {s : Chain}

theorem checked (ready : Mutex.Ready p s) (ok : check p s = true) :
    make p root.budget s.first.before = some (first s) ∧
    wrapper p root.budget (Mutex.created s.first.change 1) = some mu ∧
    current (s.first.sent grant) = none ∧
    make p root.budget (s.mid grant) = some (counter (s.mid grant)) ∧
    wrapper p root.budget (register (s.mid grant) s.ctrl 2) = some word ∧
    current (s.sent grant) = none := by
  simp only [check,Bool.and_eq_true,Option.any_eq_true,Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨⟨⟨⟨⟨_,mk,a⟩,_,wrap,c⟩,no⟩,_,new,d⟩,_,pack,e⟩,last⟩ := ok
  refine ⟨?_,?_,no,?_,?_,last⟩
  · split at a <;> try contradiction
    have read := (prepared mk).read
    have orig := (Mutex.made ready.first.first).moved
    change readOperand _ (.Move 7) = some (_,_) at read
    obtain ⟨v,storeEq⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans orig))
    dsimp only at v storeEq
    rw [mk,v,storeEq]
    rfl
  · split at c <;> try contradiction
    exact wrap
  · split at d <;> try contradiction
    have read := (prepared new).read
    have orig : readOperand (store (s.mid grant)) (.Const (.Int "0" .U64)) =
        some (EchoCounter.word 0,store (s.mid grant)) := by
      have zero : Raw.Full.constant (.Int "0" .U64) = some (EchoCounter.word 0) := by cbv
      simp [readOperand,zero]
    obtain ⟨v,storeEq⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans orig))
    dsimp only at v storeEq
    rw [new,v,storeEq]
    rfl
  · split at e <;> try contradiction
    exact pack

theorem installed (h : Mutex.Ready p s) :
    registered p root.budget s.first.before (first s) 1 = Mutex.created s.first.change 1 := by
  have prior := Mutex.made h.first.first
  have ctrl := (stepped prior.step).2.2.2.2.2
  unfold registered Mutex.created
  rw [prior.frame]
  exact congrArg (fun c => (⟨c,_,_⟩ : Start)) ctrl.symm

theorem wraps (h : Mutex.Ready p s) (o : Heap.Oracle) :
    second p root.budget s.first.before (first s) s.firstPool 1 10 mu o = s.first.pool o := by
  have eq := (stepped h.first.second).2.2.2.2.2
  unfold second
  have same : registered p root.budget s.first.before (first s) s.firstPool.cells.next =
      Mutex.created s.first.change 1 := installed h
  unfold update
  rw [same]
  unfold Mutex.Ticket.pool Mutex.issued Mutex.output
  change s.first.cursor = next p root.budget (Mutex.created s.first.change 1) at eq
  rw [eq]
  rfl

theorem atomic (h : Mutex.Ready p s) (o : Heap.Oracle) :
    registered p root.budget (s.mid o) (counter (s.mid o)) 2 =
      register (s.mid o) s.ctrl 2 := by
  have eq := (stepped (counterParts (h.counter o)).2.2.1).2.2.2.2.2
  change s.ctrl = next p root.budget (s.mid o) at eq
  rw [eq]
  rfl

theorem stores (h : Mutex.Ready p s) (o : Heap.Oracle) :
    second p root.budget (s.mid o) (counter (s.mid o)) (s.resumed o) 1 10 word o = s.post o := by
  have eq := (stepped ((counterParts (h.counter o)).2.2.2 2)).2.2.2.2.2
  have same : registered p root.budget (s.mid o) (counter (s.mid o)) (s.resumed o).cells.next =
      register (s.mid o) s.ctrl 2 := atomic h o
  unfold second
  unfold update
  rw [same]
  change s.next = next p root.budget (register (s.mid o) s.ctrl 2) at eq
  rw [Mutex.Chain.post,eq]
  rfl

#print axioms checked
#print axioms installed
#print axioms wraps
#print axioms atomic
#print axioms stores

end Echo
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
