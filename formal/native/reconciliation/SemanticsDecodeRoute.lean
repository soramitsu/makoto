import SemanticsDecodeIndex
import DispatchProgram
import InnerEntry

/-! A selected row determines a decoder coordinate. For the IT cases
the precondition follows from its actual high-bit tests and 16-bit width. -/
namespace NiuePay.SemanticsDecode
open Dispatch InnerChain InnerRealized
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536
noncomputable section

def AllGroups := ∀ (g : String) (word : Nat) (before after : Int) (fn : String) (xs : List Nat),
  sourceGroup g word before = (after,.call fn xs) →
  Selected (decide (g = "T16")) word before after fn xs

theorem noThumb (arms : List Arm) (w : Nat)
    (ok : arms.all (fun a => a.2 != "T16") = true) : route false arms w ≠ some "T16" := by
  intro h
  unfold route at h
  cases f : arms.find? (fun a => a.1.all (hits false w)) with
  | none => simp [f] at h
  | some a =>
    have miss := List.all_eq_true.mp ok a (List.mem_of_find?_eq_some f)
    have eq : a.2 = "T16" := by simpa only [f,Option.map_some,Option.some.injEq] using h
    simp [eq] at miss

theorem thumb (isa : String) (w : Nat) (yes : Dispatch.select false isa w = some "T16") :
    isa = "T16" := by
  unfold Dispatch.select at yes
  split at yes
  · exact False.elim (noThumb sourceA64 w (by decide +kernel) yes)
  split at yes
  · exact False.elim (noThumb sourceA32 w (by decide +kernel) yes)
  split at yes
  · exact Option.some.inj yes
  · contradiction

theorem itNames_eq : InnerEntry.names = itNames := by decide +kernel

def Fits (isa : String) (w : Nat) := w < if isa = "T16" then 65536 else 4294967296
instance fitsDecidable (isa : String) (w : Nat) : Decidable (Fits isa w) := by
  unfold Fits
  infer_instance

variable {α : Type}
def issued (a : Environment α) (isa : String) (w : Nat) : Environment α :=
  {a with regs := {a.regs with word := BitVec.ofNat 32 w, aarch32 := isa != "A64"}}

def Chosen (fn : String) (j : Fin 3909) := (decoder j).name = fn

open Classical in
def position (fn : String) : Option (Fin 3909) :=
  if found : ∃ j, Chosen fn j then some (Classical.choose found) else none

theorem selectPosition (all : AllGroups) (a : Environment α) {isa fn : String}
    {w : Nat} {before after : Int} {xs : List Nat}
    (hit : decode false isa w before = (after,.call fn xs)) (unlisted : fn ∉ leaves)
    (fits : Fits isa w) :
    before < after ∧ ∃ j, position fn = some j ∧ Chosen fn j ∧
      InnerEntry.fetch (issued a isa w) j := by
  unfold decode at hit
  cases route : Dispatch.select false isa w with
  | none => simp [route] at hit
  | some g =>
    simp only [route,Bool.false_eq_true,if_false] at hit
    obtain ⟨advance,_,_,_,_,_,_,_,_,_,_,_,_,link⟩ := all _ _ _ _ _ _ hit
    rcases link with leaf | ⟨j,name,qualify⟩
    · exact False.elim (unlisted leaf)
    have found : ∃ i, Chosen fn i := ⟨j,name⟩
    let i := Classical.choose found
    have right : (decoder i).name = fn := Classical.choose_spec found
    refine ⟨advance,i,by simp only [position,dif_pos found,i],right,?_⟩
    intro needs
    rw [itNames_eq,right] at needs
    obtain ⟨mode,low⟩ := qualify needs
    have hg : g = "T16" := of_decide_eq_true mode
    subst g
    have hi := thumb _ _ route
    subst isa
    have small : w < 65536 := fits
    have half : (BitVec.ofNat 16 w).toNat = w := Nat.mod_eq_of_lt small
    have full : (BitVec.ofNat 32 w).toNat = w := Nat.mod_eq_of_lt (by change w < 4294967296; omega)
    refine ⟨⟨true,true,BitVec.ofNat 16 w⟩,?_,by rfl,?_⟩
    · have top := low small
      have mod : w / 2048 % 32 = w / 2048 := Nat.mod_eq_of_lt (by omega)
      simp [InnerPrimitive.encoding,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,mod,top]
    · exact full.trans half.symm

#print axioms noThumb
#print axioms thumb
#print axioms itNames_eq
#print axioms selectPosition
end
end NiuePay.SemanticsDecode
