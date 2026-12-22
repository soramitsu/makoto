import RuntimeEmission

/-! Wrapper and width correspondence for an independent emission of the
unchanged Arm source. RuntimeEmission contains the fresh statement trees
and arithmetic data. None of these declarations changes the old programs. -/

namespace NiuePay.TopControl
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Live

theorem width_eq (enc : Nat) : length emission enc = sailLength enc := by
  by_cases h : enc = 2 <;> simp [length,emission,sailLength,h]

/-- Equality of the control and integer operations of signed fdiv_int.
The runtime contract for tdiv_int requires a nonzero second argument. -/
theorem division_eq (x y : Int) (_nonzero : y ≠ 0) :
    divide emission x y = sailDivide x y := by
  by_cases a : x < 0 <;> by_cases b : y > 0 <;>
    by_cases c : x > 0 <;> by_cases d : y < 0 <;>
    simp [divide,emission,arithmetic,sailDivide,a,b,c,d]

theorem step_eq (enc : Nat) : step emission enc 8 = sailOffset enc := by
  unfold step sailOffset
  rw [width_eq,division_eq _ _ (by decide)]
  rfl

theorem step_bytes (enc : Nat) :
    step emission enc 8 = if enc = 2 then 2 else 4 := by
  rw [step_eq]
  by_cases h : enc = 2 <;> simp only [sailOffset,sailLength,h,↓reduceIte] <;> rfl

theorem runtime_increment {α : Type} (invoke : Invoke α) (k : Tree) (f : Frame α) :
    eval invoke (advance emission 8 k) f =
      eval invoke k {f with world := increment false f.world} := by
  rw [advance_eval,step_bytes]
  by_cases h : f.world.reg .enc = 2 <;> simp [increment,h]

theorem bounds_eq (n : Int) :
    arithmetic {x := n} emission.bounds ≠ 0 ↔ 0 ≤ n - 1 ∧ n - 1 < 64 := by
  by_cases b : n - 1 < 64 <;> simp [emission,arithmetic,b]

theorem high_safe (n : Int) (ok : arithmetic {x := n} emission.bounds ≠ 0) :
    let hi := arithmetic {x := n} emission.high
    0 ≤ hi ∧ hi < 64 ∧ -(2^63 : Int) ≤ hi ∧ hi < 2^63 := by
  have bounds := (bounds_eq n).mp ok
  change 0 ≤ n-1 ∧ n-1 < 64 ∧ -(2^63 : Int) ≤ n-1 ∧ n-1 < 2^63
  omega

theorem address_eq (pc enc : Nat) (n : Int) :
    address emission pc enc n = sailAddress pc enc n := by
  unfold address sailAddress
  by_cases ok : arithmetic {x := n} emission.bounds ≠ 0
  · have h := (bounds_eq n).mp ok
    have upper : arithmetic {x := n} emission.high = n-1 := rfl
    have lower : arithmetic {x := n} emission.low = 0 := rfl
    have d : emission.nextDivisor = 8 := rfl
    rw [if_pos h]
    simp [ok,upper,lower,d,step_eq]
  · have h := mt (bounds_eq n).mpr ok
    rw [if_neg h]
    simp [Decidable.not_not.mp ok]

theorem il32_eq (enc : Nat) (valid : Bool) :
    exception32 emission enc valid = sailIL enc valid := by
  unfold exception32
  rw [width_eq]
  cases valid <;> by_cases e : sailLength enc = 32 <;> simp [emission,arithmetic,sailIL,e]

theorem il64_eq (enc : Nat) (valid from32 : Bool) :
    exception64 emission enc valid from32 = sailIL64 enc valid from32 := by
  unfold exception64
  rw [width_eq]
  cases valid <;> cases from32 <;> by_cases e : sailLength enc = 32 <;>
    simp [emission,arithmetic,sailIL64,sailIL,e]

theorem table32 : cAArch32_ExceptionClass = sailAArch32_ExceptionClass := by rfl

theorem table64 : cAArch64_ExceptionClass = sailAArch64_ExceptionClass := by rfl

theorem class32_eq :
    cClass32 emission cAArch32_ExceptionClass = sailClass32 sailAArch32_ExceptionClass := by
  unfold cClass32 sailClass32
  rw [table32]
  congr 1
  funext s v
  rw [il32_eq]

theorem class64_eq :
    cClass64 emission cAArch64_ExceptionClass = sailClass64 sailAArch64_ExceptionClass := by
  unfold cClass64 sailClass64
  rw [table64]
  congr 1
  funext s v
  rw [il64_eq]

end Live

theorem same_sail : freshSail = sail := by
  funext proc
  cases proc <;> rfl

theorem patched_source : patched = exposed freshSail := by
  funext proc
  cases proc <;> rfl

theorem patched_eq : patched = exposed sail := by rw [patched_source,same_sail]

theorem patched_corrected : patched = corrected := patched_eq.trans repaired_eq.symm

theorem patched_ranked : Ranked patched := by rw [patched_corrected]; exact corrected_ranked

theorem patched_unrestricted {α : Type} (ext : Handler α) (depth : Nat) :
    run patched ext depth = run sail ext depth :=
  replacement patched_eq ext depth

theorem patched_dispatch {α β : Type}
    (decode : Decode β) (deq : ∀ isa word see, decode true isa word see = decode false isa word see)
    (body : Resume α β) (other : Handler α) (depth : Nat) :
    run patched (link decode body other true) depth =
      run sail (link decode body other false) depth :=
  linked_replacement patched_eq decode deq body other depth

theorem patched_step {α : Type} (ext : Handler α) (finite : Terminating ext)
    (w : World α) (extra : Nat) :
    Equivalent (run patched ext 7 .step [] w) (run sail ext (7 + extra) .step [] w) := by
  rw [patched_unrestricted]
  exact seven sail source_ranked ext finite extra .step [] w

namespace Paths
theorem patched_pending (pc word : Nat) :
    inspect patched .pending pc word =
      .done pc (-1) (fetch64 pc ++ attempt pc word ++
        [("UsingAArch32",[]),("AArch64_TakePhysicalSErrorException",[1])] ++ cycle false)
        [(-1,0,word,14,10)] := by rfl'

theorem patched_thumb :
    finalPC (inspect patched .thumb 4096 0x1234 true) = some 4098 := by rfl
end Paths
end NiuePay.TopControl
