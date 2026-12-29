import GuardSequences
import FailureFlow
namespace Norito.Release.FailureImage
open Norito.Release.FailureFlow Norito.Release.Guards Norito.Native.Flow

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def env : Env := ⟨#[@0@], #[@1@], #[@2@], #[@3@]⟩
@4@def gates : List Gate := [@5@]
def model : Model := ⟨env, (fun pc => @6@ ≤ pc && pc < @7@ && pc % 4 == 0 && @8@), (fun pc => gates.find? (fun g => g.pc == pc)), @9@⟩
theorem validGate (pc : Nat) (g : Gate) (found : model.gate pc = some g) : GateReturns model.slot g := by
  change gates.find? (fun g => g.pc == pc) = some g at found
  have member : g ∈ gates := List.mem_of_find?_eq_some found
  simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with @10@
@11@def starts : List Nat := [@12@]
theorem startsLive : starts.all model.live = true := by decide +kernel
def fatalSites : List Nat := [@13@]
theorem deadSites : fatalSites.all (fun pc => !model.live pc) = true := by decide +kernel
theorem redirected : Norito.Release.Bounds.decode model.env false 0 0 @14@ @15@ = some (.go @16@) ∧ wordOK model @14@ @15@ = false := by decide +kernel
end Norito.Release.FailureImage
