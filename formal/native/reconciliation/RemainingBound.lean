import RemainingRangeRows
import RemainingSelectors

/-! Discharge the operand-domain premise of RemainingEffect.reached
for ordinary calls. The extension decoders require their size test. -/
namespace NiuePay.RemainingRanges
open RemainingEffect OperandMachine OperandSites
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option autoImplicit false
noncomputable section

def Gate (r : Registers) (b : Binding) :=
  ∀ t ∈ inventory, t.number.val = b.program → t.mode = b.target.source → permitted r t.minimum

theorem no_test : inventory.all (fun t => t.mode == .extend || t.minimum == 0) = true :=
  by decide +kernel

theorem automatically (r : Registers) (b : Binding) (simple : b.target.source ≠ .extend) :
    Gate r b := by
  intro t h _ mode
  have bound := List.all_eq_true.mp no_test t h
  simp only [Bool.or_eq_true,beq_iff_eq,mode,simple,false_or] at bound
  unfold permitted
  rw [bound]
  exact Nat.zero_le _

theorem certified (r : Registers) (d : InnerJoin.Decoder) (i : Nat)
    (b : Binding) (atSite : bindings[d.offset+i]? = some (some b))
    (plain : ordinary b = true) (guard : Gate r b) :
    ∀ (lt : i < d.count),
      let p := InnerJoin.lookup d ⟨i,lt⟩
      ∀ (ok : atCall p r) (args : Args),
        (∀ c, evaluate p r ok c = some (.invoke args)) → valid args b.target.source := by
  have here : b ∈ bindings.filterMap id :=
    List.mem_filterMap.mpr ⟨some b,List.mem_of_getElem? atSite,rfl⟩
  obtain ⟨t,mem,num,mode,safe⟩ := supply b here plain
  intro lt p ok args outputs
  have pos : t.number = p.index := Fin.ext (num.trans (RemainingEffect.site d ⟨i,lt⟩ b atSite).1)
  have eq : p.program = t.program := by
    have out := t.same
    rw [pos] at out
    exact out
  rw [← mode]
  exact domain p r t safe (guard t mem num mode) eq ok args outputs

#print axioms no_test
#print axioms automatically
#print axioms certified
end
end NiuePay.RemainingRanges
