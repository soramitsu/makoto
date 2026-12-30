import HostTypedDetachWhole

/-! The constructor run chooses the actual starting point of the
    scheduler replay. Both allocation failure paths exit earlier.
    All three alternatives use the same table and decoded program. -/
namespace Makoto.S1.Cooperative.Network.Typed.Detach
open Schema HostLive.StaticFlow.CellStep
open Mutex (Start)
open Mutex.Accept
open Choices
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {bs : List UInt8} {p : Schema.Program} {s : Mutex.Chain}

def Opening (p : Schema.Program) (s : Mutex.Chain) : Prop :=
  ∃ header launch z child, Mutex.Accept.inspect p = some (s,header,launch,z,child) ∧
    Captures child ∧ Raw.beginAt Raw.machine p 14 = some child.ctrl ∧
    launch.ctrl.ticks = 57 ∧ z.ctrl.ticks = 62 ∧
    ∀ (o : Heap.Oracle) (service : Service),
    if o 0 && o 1 then
      Forced (Choices.machine p o service) s.firstPool 7 (.running (incoming s o launch)) ∧
      Scheduled p o s header launch z child ∧
      ∀ yes, ∃ stop final, Post.validate p z (Post.selected yes) = some (stop,final) ∧
        Paired p o s launch z child yes stop final ∧
        ∀ seed now log codes value, Threshold p launch child final yes
          (registry s o launch seed now log) codes value
    else
      Forced (Choices.machine p o service) s.firstPool (if o 0 then 6 else 3)
        (.exit (Raw.Full.number 2 .U8))

theorem opening (ok : Decision.inspect bs = some (p,s)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ Opening p s := by
  letI : Raw.Full.Goal.Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  obtain ⟨unique,launch,z,child,_,_,_,checked,_⟩ := Decision.inspectSound ok
  obtain ⟨header,input⟩ := checked.inspect
  obtain ⟨_,_,fn⟩ := checked.launchFn
  have a := scheduled input fn (o := fun _ => true) rfl rfl
  refine ⟨unique,header,launch,z,child,input,captured a,(checkedChild a).1,
    a.approach.atCopy.ticks,a.control,?_⟩
  intro o service
  have reach := Choices.prelude input o service
  split
  · rename_i allowed
    rw [if_pos allowed] at reach
    obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp allowed
    have h := scheduled input fn first second
    refine ⟨reach,h,?_⟩
    intro yes
    cases yes with
    | false =>
      obtain ⟨_,ready⟩ := checked.refused
      have path := paired h ready
      exact ⟨_,_,ready,path,path.threshold a.approach.atCopy.ticks⟩
    | true =>
      obtain ⟨_,ready⟩ := checked.granted
      have path := paired h ready
      exact ⟨_,_,ready,path,path.threshold a.approach.atCopy.ticks⟩
  · rename_i denied
    rw [if_neg denied] at reach
    exact reach

#print axioms opening
end Makoto.S1.Cooperative.Network.Typed.Detach
