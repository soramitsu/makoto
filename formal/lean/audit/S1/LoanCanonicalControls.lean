import LoanCanonicalRelease
import LoanCanonicalInfinite

/-! Reader shape checks, negative conditions and a concrete instance
containing all constructors. Skip emits no statement. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical
open Control Steps
open Sequence.Certificates.NestedReceipt
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

namespace Samples

def every : Fragment := .seq (.seq .skip .dispatch) (.choose .innerLoop .resume)

theorem branch : decode Release.actual 9 16 = some (counter every) ∧
    firstLength (counter every) = 6 ∧ width every = 3 :=
  ⟨Release.parsed,rfl,rfl⟩

theorem old_shape :
    decode Release.actual 9 16 ≠ some (sequence (Steps.emit every)) := by
  rw [branch.1]
  intro same
  have length := congrArg firstLength (Option.some.inj same)
  change 6 = 4 at length
  contradiction

theorem wrong_guard : decode Release.actual 9 16 ≠
    some (counter (.seq .dispatch (.choose .resume .innerLoop))) := by
  rw [branch.1]
  intro same
  change some (context (updated (lower every 7 .skip))) = _ at same
  simp [counter,context,updated,lower,every,prepend,width,loopAt] at same

theorem malformed :
    read 3 1 [probe (.Continue 1)] = none ∧
    read 2 1 [probe (.Call none (.Fn 8) [.Shared ⟨1,[]⟩] [])] = none ∧
    read 0 0 (source every) = none := ⟨rfl,rfl,rfl⟩

private def zero : Fixture.Row := ⟨0,0,0,0,0,0,0⟩
private def exampleInput : Steps.Input := ⟨zero,zero,zero,zero⟩
private def current : Frame :=
  setSlot (setSlot (argument 2 exampleInput.write.value) 2 (some (.num .u8 1)))
    3 (some (.num .u16 1))

theorem short_layout : ¬ Preserves 2 (loopAt 8) := by
  intro ok
  have two : Lengths.SourceValues.Octet 2 := by unfold Lengths.SourceValues.Octet; decide
  have h : Header 2 2 0 := ⟨two,two,by unfold Word; decide,rfl⟩
  have pass := Release.turn Release.live exampleInput exampleInput h rfl
  have bad := ok (q := fun _ _ => True) (r := exampleInput) (s := current)
    pass ⟨rfl,rfl,rfl,rfl⟩ (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  obtain ⟨inv,⟨k,start⟩,step⟩ := bad
  obtain ⟨x,read,_,_,b,⟨_,flag⟩,next⟩ := step k current start
  change some (Value.num .u8 2) = some (Value.num .u8 x) at read
  have eq : x = 2 := by simpa [Value.num] using read.symm
  subst x
  change some (Value.scalar (.flag true)) = some (Value.scalar (.flag b)) at flag
  have test : b = true := by simpa using flag.symm
  subst b
  obtain ⟨_,_,_,⟨_,ty,slot,_⟩,_⟩ := next
  change none = some ty at slot
  contradiction

theorem zero_step :
    ¬ Contracts.Satisfied (argument 0 exampleInput.value) none Contracts.helper.pre := by
  simp [Contracts.Satisfied,Contracts.helper,CoreVC.eval,Bridge.compute,Contracts.scalarState,
    Contracts.number,Value.num,argument,bindArray,setSlot]

#print axioms branch
#print axioms old_shape
#print axioms wrong_guard
#print axioms malformed
#print axioms short_layout
#print axioms zero_step
end Samples
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical
