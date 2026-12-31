import HostPayloadDecision

/-! A correct scalar return and a precise count of zero handles
    cannot distinguish an abandoned empty cell or worker. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Schedule.Payload.Abandoned
open Tasks.Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

inductive Frame where
  | launch
  | publish
  | done

def machine : Tasks.Machine Frame Unit Unit where
  wrap _ x _ := x
  dispatch
    | .launch => .spawn 1 .done (fun _ => .done)
    | .publish => .newCell ⟨.mutex,1,()⟩ (fun _ => .done)
    | .done => .ret ()

def ordinary (q : Frame) :=
  judge machine closed (fun _ => true) 3 (Tasks.initial 0 q)

def checked (q : Frame) :=
  Inventory.review machine closed ⟨fun _ => [],fun _ => []⟩ (fun _ => []) [] (fun _ => true) 3
    (Tasks.initial 0 q)

theorem worker : ordinary .launch = some true ∧ checked .launch = false := by
  exact ⟨rfl,rfl⟩

theorem cell : ordinary .publish = some true ∧ checked .publish = false := by
  exact ⟨rfl,rfl⟩

theorem noObligation : ordinary .done = some true ∧ checked .done = true := by
  exact ⟨rfl,rfl⟩

theorem rejection {q : Frame} (bad : checked q = false) {s : SharedHeap.State}
    (empty : s.refs = []) :
    ¬ Inventory.Correct machine ⟨fun _ => [],fun _ => []⟩ (fun _ => []) s (fun _ => true) 3 0 q := by
  intro ok
  have responses (a : Tasks.Pool Frame Unit) : Tasks.Selection.Terminal.Search.Supports machine closed a := by
    intro _ _ frame _
    cases frame <;> exact ⟨_,rfl⟩
  have yes := Inventory.required exactClosed (fun a _ => responses a) ok
  rw [empty] at yes
  exact Bool.noConfusion (bad.symm.trans yes)

#print axioms worker
#print axioms cell
#print axioms noObligation
#print axioms rejection
end Makoto.S1.Raw.Full.SharedHeap.Schedule.Payload.Abandoned
