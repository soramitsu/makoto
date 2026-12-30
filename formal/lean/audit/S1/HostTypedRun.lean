import HostTypedPlay
import HostTypedOrdinary
namespace Makoto.S1.Cooperative.Network.Typed
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {C S U E V : Type} {cur : Raw.Cursor C} {p : Program} {f : Func}
    {b : Raw.Budget} {eng : Raw.Full.Engine S U E} {cfg : Raw.Config C}
    {s : S} {d : Raw.Full.Reply S U} {n : Nat}

variable {fid : Nat} {args : List Raw.Full.Value} {input : Raw.Full.Calls.Oracle}
    {out : Raw.Full.Calls.Good}

theorem plain (cur : Raw.Cursor C) (p : Program) (f : Func) :
    Local cur Raw.Full.Calls.engine p f :=
  fun q _ _ effect => ordinary (cfg := q) effect

def Scheduled (p : Program) (fid : Nat) (b : Raw.Budget) (codes : Codes Raw.Full.Value)
    (seed : Seed) (out : Raw.Full.Calls.Good) :=
  let xs := supply Raw.Full.unit out.value out.choices
  0 < xs.length ∧ xs.length = out.choices.length ∧
    run Raw.machine p b codes (initial Raw.machine p fid seed) xs =
      final seed out.value out.state.ticks ∧
    run Raw.source p b codes (initial Raw.source p fid seed) xs =
      final seed out.value out.state.ticks

/-- Both machines compute the entire typed store history as they
    schedule. Their answers are outputs of the execution. -/
def Delivered (p : Program) (fid : Nat) (args : List Raw.Full.Value) (b : Raw.Budget)
    (n : Nat) (input : Raw.Full.Calls.Oracle) (codes : Codes Raw.Full.Value)
    (seed : Seed) (out : Raw.Full.Calls.Good) :=
  let xs := supply Raw.Full.unit out.value out.choices
  ∃ f q m, Raw.Full.Calls.Begins p fid args b f q m ∧
    let store := Raw.Full.Calls.boot f fid m b input
    play Raw.machine Raw.Full.Calls.engine p f b codes Raw.Full.unit n
      (initial Raw.machine p fid seed) store =
        some ⟨final seed out.value out.state.ticks,out.memory,xs,out.history⟩ ∧
    play Raw.source Raw.Full.Calls.engine p f b codes Raw.Full.unit n
      (initial Raw.source p fid seed) store =
        some ⟨final seed out.value out.state.ticks,out.memory,xs,out.history⟩

theorem both (ok : Raw.Full.Calls.enter p fid args b n input = .success out)
    (codes : Codes Raw.Full.Value) (seed : Seed) :
    Scheduled p fid b codes seed out ∧ Delivered p fid args b n input codes seed out := by
  obtain ⟨f,q,m,begins,ran⟩ := Raw.Full.Calls.opened ok
  let store := Raw.Full.Calls.boot f fid m b input
  have atMachine := begins.2.2.1
  have atSource := begins.2.2.2.1
  have sourceRun : Raw.Full.drive Raw.source Raw.Full.Calls.engine p f b n
      (Raw.erase Raw.machine q) store =
      .success ⟨Raw.erase Raw.machine out.state,out.memory,out.value,out.choices,out.history⟩ := by
    rw [← Raw.Full.simulates]
    unfold store
    rw [ran]
    rfl
  obtain ⟨yes,ma,actual⟩ := playback Raw.Full.Calls.lawful (plain _ _ _) ran codes seed Raw.Full.unit
  obtain ⟨_,so,model⟩ := playback Raw.Full.Calls.lawful (plain _ _ _) sourceRun codes seed Raw.Full.unit
  constructor
  · refine ⟨?_,supplyLength _ _ _,?_,?_⟩
    · rw [supplyLength]
      cases h : out.choices with
      | nil => exact False.elim (yes h)
      | cons => exact Nat.succ_pos _
    · rw [start seed atMachine]; exact actual
    · rw [start seed atSource]; exact model
  · refine ⟨f,q,m,begins,?_,?_⟩
    · rw [start seed atMachine]; exact ma
    · rw [start seed atSource]; exact so

theorem executes (ok : Raw.Full.Calls.enter p fid args b n input = .success out)
    (codes : Codes Raw.Full.Value) (seed : Seed) :
    Scheduled p fid b codes seed out :=
  (both ok codes seed).1

#print axioms plain
#print axioms both
#print axioms executes
end Makoto.S1.Cooperative.Network.Typed
