import LoanMachineRelease

/-! A concrete non-vacuity check for each positive input to count. This
uses the operational entry state and the scalar step function. The
finite bound is for finding the first return, not for proving safety. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined
open CoreVC.Native
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 131072

def observes (n : Int) : Nat → Machine.Config → Bool
  | 0,_ => false
  | k+1,c =>
    match Machine.step prog c with
    | some (.pop e,_) => e.args == [n]
    | some (_,b) => observes n k b
    | none => false

theorem bytes :
    (List.range 255).all (fun i => observes (i+1 : Nat) 16 (Dispatch.procedureStart (i+1 : Nat))) =
      true := by decide +kernel

theorem first {n : Int} (h : 0 < n ∧ n ≤ 255) :
    observes n 16 (Dispatch.procedureStart n) = true := by
  have mem : (n-1).toNat ∈ List.range 255 := List.mem_range.mpr (by omega)
  have seen := List.all_eq_true.mp bytes _ mem
  have eq : ((↑((n-1).toNat + 1) : Int)) = n := by omega
  rw [eq] at seen
  exact seen

theorem extract {n : Int} {c : Machine.Config} {k : Nat} (h : observes n k c = true)
    {a : Machine.Config} {m : Nat} (path : Machine.Prefix prog a m c) :
    ∃ j b e z, j < m+k ∧ Machine.Prefix prog a j b ∧
      Machine.step prog b = some (.pop e,z) ∧ e.args = [n] := by
  induction k generalizing c m with
  | zero => contradiction
  | succ k ih =>
    rw [observes] at h
    cases edge : Machine.step prog c with
    | none => rw [edge] at h; contradiction
    | some pair =>
      obtain ⟨l,z⟩ := pair
      rw [edge] at h
      cases l with
      | pop e => exact ⟨m,c,e,z,by omega,path,edge,eq_of_beq h⟩
      | silent | push =>
        obtain ⟨j,b,e,d,lt,prev,st,args⟩ := ih h (.snoc path edge)
        exact ⟨j,b,e,d,by omega,prev,st,args⟩

#print axioms bytes
#print axioms first
#print axioms extract
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined
