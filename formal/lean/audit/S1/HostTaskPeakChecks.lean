import HostTaskPeakFinal

/-! Exercise both previously excluded continuation shapes and an
    actual nested spawn cursor with an arbitrary surrounding data
    state. A second copy of the parent cannot serve as the child. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Raw ExampleCuts

theorem waitPaid : measure (level program) budget waiting.state <
    measure (level program) budget initial :=
  Passage.spend (.one (a := { moreTasks := true }) rfl) (strict waitCut.1) waitCut.2.2.1

theorem returnPaid : measure (level program) budget callbackReturned.state <
    measure (level program) budget callbackEntered.state :=
  Passage.spend (.one (a := {}) rfl) (strict waitCut.1) returnCut.1

namespace LaunchCheck

def nested : Raw.Block := [⟨.Spawn 0 1 [],1,span⟩]

def parent : Raw.Block := [⟨.If (.Copy 0) nested [],0,span⟩,⟨.Return none,3,span⟩]

def exampleGraph : Schema.Program :=
  {program with fns := [{ExampleCuts.declaration "parent" parent with effects := [.Thread,.Alloc]},
    ExampleCuts.declaration "worker" callback]}

def startHere : Raw.Config Window := ⟨Raw.start Raw.machine 0 parent,[],0⟩

def atSite := (Raw.step Raw.machine exampleGraph budget { condition := true } startHere).state
def resumed := (Raw.step Raw.machine exampleGraph budget {} atSite).state
def worker : Raw.Config Window := ⟨Raw.start Raw.machine 1 callback,[],0⟩

variable {obs : Machine.Obs}

def atCtrl (q : Node obs) (c : Raw.Config Window) := { q with ctrl := c }

theorem graphOK : Suitable exampleGraph (tier exampleGraph) :=
  (accepted (p := exampleGraph) rfl).2.2

theorem valid : Sourced exampleGraph startHere := Sourced.begin (i := 0) rfl

theorem fork (q : Node obs) :
    Fork exampleGraph budget (atCtrl q startHere) (atCtrl q worker) (fun _ => atCtrl q resumed) atSite :=
  ⟨.inr (.one (a := { condition := true }) rfl),
   ⟨⟨nested,0⟩,[.block ⟨parent,1⟩],0,1,[],1,span,⟨nested,1⟩,rfl,rfl,rfl⟩,
   fun _ => .one (a := {}) rfl⟩

theorem funded (q : Node obs) (id : Tasks.TaskId) :
    measure (tier exampleGraph) budget resumed + measure (tier exampleGraph) budget worker <
      measure (tier exampleGraph) budget startHere ∧
    measure (tier exampleGraph) budget resumed < measure (tier exampleGraph) budget startHere :=
  ⟨(fork q).funded graphOK valid id,((fork q).follows none).spend graphOK valid⟩

theorem refused (q : Node obs) (s : Raw.Config Window) :
    ¬ Fork exampleGraph budget (atCtrl q startHere) (atCtrl q startHere)
      (fun _ => atCtrl q resumed) s := by
  intro made
  have lt := made.funded graphOK valid 1
  exact Nat.not_lt_of_ge (Nat.le_add_left _ _) lt

end LaunchCheck

#print axioms waitPaid
#print axioms returnPaid
#print axioms LaunchCheck.fork
#print axioms LaunchCheck.funded
#print axioms LaunchCheck.refused
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
