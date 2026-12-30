import HostTaskGrowthEntry
import HostTaskEchoIssued

/-! Both Echo continuations preserve every non-limit dispatch of
    the socket machine. The initial constructors and option branches
    retain precedence over the extended driver. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Growth
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs)
variable {m k : Mutex.Machine} {o : Heap.Oracle} {worker big : Raw.Budget}
    {q : Mutex.Start} {before after : Phase emptyObs} {req : HostBox.Request emptyObs}

theorem options (p : Schema.Program) (h : Extends m k) :
    Extends (Echo.choices p m) (Echo.choices p k) := by
  refine ⟨h.arithmetic,?_⟩
  intro q prior
  simp only [Echo.choices] at prior ⊢
  split
  · rfl
  split
  · rfl
  exact h.keep q (by simp_all)

theorem parent (p : Schema.Program) (o : Heap.Oracle) (b worker : Raw.Budget) :
    Extends (Relay.Entry.Socket.system p o worker) (Again.system p o b worker) :=
  ⟨rfl,fun _ ok => Again.same ok⟩

theorem second (p : Schema.Program) (o : Heap.Oracle) (b worker : Raw.Budget) :
    Extends (Again.system p o b worker) (Again.extended p o b worker) :=
  ⟨rfl,fun _ ok => Again.handled ok⟩

def original (p : Schema.Program) (o : Heap.Oracle) (worker : Raw.Budget) :=
  Echo.choices p (Relay.Entry.Socket.system p o worker)

def longer (p : Schema.Program) (o : Heap.Oracle) (b worker : Raw.Budget) :=
  Echo.choices p (Again.extended p o b worker)

theorem enlarged (p : Schema.Program) (o : Heap.Oracle) (b worker : Raw.Budget) :
    Extends (original p o worker) (longer p o b worker) :=
  options p ((parent p o b worker).chain (second p o b worker))

theorem unchanged (ran : Reach p f req (original p o worker) before after)
    (ok : after ≠ .jobs (.fault .limit)) (b : Raw.Budget) :
    Reach p f req (longer p o b worker) before after :=
  (enlarged p o b worker).runs ran ok

theorem replaced (base : Contains big root.budget) (service : Contains big worker)
    (extra : Contains big b)
    (change : (longer p o b worker).dispatch q ≠ (original p o worker).dispatch q) :
    (original p o worker).dispatch q = .fault .limit ∧
      OnReplies p big m q ((longer p o b worker).dispatch q) := by
  refine ⟨Classical.byContradiction (fun ok => change ((enlarged p o b worker).keep q ok)),?_⟩
  simp only [longer,original,Echo.choices] at change ⊢
  by_cases left : (q.aux 14).isSome = true
  · exact False.elim (change (by simp only [if_pos left]))
  rw [if_neg left] at change ⊢
  by_cases right : (q.aux 9).isSome = true
  · exact False.elim (change (by simp only [if_neg left,if_pos right]))
  rw [if_neg right]
  exact Again.extendReplies base service extra


#print axioms options
#print axioms parent
#print axioms second
#print axioms enlarged
#print axioms unchanged
#print axioms replaced
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Growth
