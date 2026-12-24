import InnerLocations

/-! The outer MOPS and mask handlers pass every expansion request
through to the same decoder-local evaluator used in the guard proof. -/
namespace NiuePay.InnerExpandRealized
open InnerPaths InnerRequests InnerHandlers
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

variable {α : Type}

theorem tickets :
    InnerGuarded.inventory.filter (fun t => decide (t.mode = .simd)) = InnerExpand.wide := by
  rfl

theorem expansion (m : Machine (World α)) (r : OperandMachine.Registers) (e : Ends α)
    (dec : String) (i : Nat) (s : Store (World α)) :
    (InnerHandlers.machine m r e dec).sail InnerExpand.name i s =
    (InnerExpand.machine m r (handlers r e) dec).sail InnerExpand.name i s := by
  have other : InnerExpand.name ≠ "CheckMOPSEnabled" := by decide
  simp only [InnerHandlers.machine,InnerObserve.install,InnerExpand.machine,scope,
    other,↓reduceIte]
  cases h : find sites dec InnerExpand.name i with
  | none => rfl
  | some site =>
    have found := List.find?_some h
    simp only [Bool.and_eq_true,beq_iff_eq] at found
    have skip : (InnerExpand.name == "DecodeBitMasks") = false := by decide
    simp only [handlers,InnerMasks.install,InnerExpand.install,request,found.1.2,
      skip,Bool.false_eq_true,↓reduceIte]

theorem environment (a : InnerRealized.Environment α) (j : Fin 3909)
    (x : InnerGuarded.Ticket) (mem : x ∈ InnerGuarded.inventory)
    (simd : x.mode = .simd) (id : x.decoder = (InnerChain.decoder j).name) :
    InnerGuarded.Environment (InnerRealized.atDecoder a j false) a.regs .simd := by
  have wide : x ∈ InnerExpand.wide := by
    rw [← tickets]
    exact List.mem_filter.mpr ⟨mem,decide_eq_true simd⟩
  let m := InnerObserve.configure (InnerRealized.base a) InnerObserve.table a.boot false
  have ok := InnerExpand.at_wide x wide m a.regs (handlers a.regs a.ends) rfl
  rw [id,simd] at ok
  refine ⟨rfl,?_⟩
  intro s t hit
  change (InnerHandlers.machine m a.regs a.ends (InnerChain.decoder j).name).sail
    InnerExpand.name 1 s = .ok t at hit
  rw [expansion] at hit
  exact ok.2 s t hit

#print axioms tickets
#print axioms expansion
#print axioms environment
end NiuePay.InnerExpandRealized
