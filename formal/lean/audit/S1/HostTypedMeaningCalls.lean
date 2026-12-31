import HostTypedMeaningInputs

/-! A total call is admitted at the original index, or at its predecessor
    when a test excludes zero. Symbolic local names can differ between
    branches. Require every equality used to recover the updated buffer. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Transfer
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def inc (a : Term) : Term := .bin .mod (.bin .add a (.int 1)) (.int 256)
def dec (a : Term) : Term := .bin .sub a (.int 1)
def updated : Term := .set false buf idx (inc idx)
def nonzero := Term.not (idx.eq (.int 0))
def recurse := (v 8 .Bool).eq .no

def writeFacts : List Term := [
  (v 4 size).eq pos,
  (v 5 byte).eq pos,
  (v 6 byte).eq (inc (v 5 byte)),
  (v 7 slice).eq (.set false buf (v 4 size) (v 6 byte)),
  (v 8 .Bool).eq (.test false (pos.eq (.int 0)))]

def predecessor (g : Obligation) (j : Nat) : Bool :=
  caller g && writeFacts.all (fun h => decide (h ∈ g.hyps)) &&
    let next := (v j size).eq (dec pos)
    decide (next ∈ g.hyps ∨ recurse.imp next ∈ g.hyps)

variable {p : Program} {m : Meaning} {ρ : Valuation} {g : Obligation} {j : Nat}

theorem originalCall (defs : workspace p = true) (law : Follows p m)
    (ok : caller g = true) (typed : Typed p ρ g) (hs : Given p ρ g.hyps) :
    Match p m ρ (total buf pos) := by
  obtain ⟨xs,i,a,b,valid⟩ := callerInput ok typed hs
  exact matchTotal defs law valid (fun _ => a) (fun _ => b)

theorem specCall (defs : workspace p = true) (law : Follows p m)
    (ok : body g = true) (typed : Typed p ρ g) (hs : Given p ρ g.hyps)
    (nz : @Term.holds (guarded p) p nonzero ρ) :
    Match p m ρ (total updated (dec idx)) := by
  obtain ⟨xs,i,a,b,valid⟩ := bodyInput ok typed hs
  have diff : i ≠ 0 := by simpa [nonzero,b,Image.int] using nz
  apply matchTotal defs law (withinSlot valid diff)
  · intro u
    simp only [updated,inc,Term.valSet,Term.valBin,Term.valInt,Term.valVar,a,b,numeric,Image.numInt]
    exact writeRow xs i
  · intro u
    simp only [dec,Term.valBin,Term.valInt,Term.valVar,b,numeric,Image.numInt]

theorem recursiveCall (defs : workspace p = true) (law : Follows p m)
    (ok : predecessor g j = true) (typed : Typed p ρ g) (hs : Given p ρ g.hyps)
    (nz : @Term.holds (guarded p) p recurse ρ) :
    Match p m ρ (total (v 7 slice) (v j size)) := by
  letI : Meaning := guarded p
  simp only [predecessor,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨base,mem⟩,guard⟩ := ok
  obtain ⟨xs,i,a,b,valid⟩ := callerInput base typed hs
  have index : ((v j size).eq (dec pos)).holds p ρ := by
    rcases guard with direct | branch
    · exact hs _ direct
    exact Term.holdsImp.mp (hs _ branch) nz
  have facts : Given p ρ writeFacts := fun h hmem => hs h (mem h hmem)
  simp only [Given,writeFacts,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq] at facts
  obtain ⟨four,five,six,seven,eight⟩ := facts
  have diff : i ≠ 0 := by
    intro zero
    have forced : ρ (.free 8 .Bool) = .bool true := by
      simpa [b,zero,judged,Image.bool] using eight
    simp [recurse,forced,Image.bool] at nz
  apply matchTotal defs law (withinSlot valid diff)
  · intro u
    simp only [Term.holdsEq,Term.valVar,Term.valSet,inc,Term.valBin,Term.valInt] at four five six seven
    rw [Term.valVar,seven,four,six,five,b,a]
    exact writeRow xs i
  · intro u
    simpa [dec,b,numeric] using index

#print axioms originalCall
#print axioms specCall
#print axioms recursiveCall
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Transfer
