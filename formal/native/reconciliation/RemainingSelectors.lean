import RemainingRanges
namespace NiuePay.RemainingSelectors
open ExecutionWrites
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option autoImplicit false
noncomputable section

def segment (key : Nat) :=
  let f : Frame := ⟨key*2^16,false,fun _ _ => 0⟩
  match observe f false t7, observe f false t8 with
  | some (i,.number size), some (j,.number index) =>
    i == j && InnerEffects.sizes.contains size.toNat &&
    decide (0 ≤ index ∧ index.toNat < 128 / size.toNat)
  | _, _ => false

def turn (key : Nat) :=
  let code := (key/32)*2^22 + (key%32)*2^16
  let f : Frame := ⟨code,false,fun _ _ => 0⟩
  match observe f false t3 with
  | some (i,.number size) =>
    let inputs : Scalar.Inputs :=
      ⟨code,fun _ n => ⟨i%(n+1),Nat.mod_lt _ (by omega)⟩,false,0,fun _ _ _ => 0⟩
    let out := (Scalar.Corpus.shape21.run inputs (by trivial)).src
    match out with
    | .number rot => i < 5 && InnerEffects.sizes.contains size.toNat &&
        decide (0 < rot ∧ rot ≤ size ∧ rot = 2*size - (key : Int))
    | _ => false
  | _ => false

theorem segments : (List.range 32).all segment = true := by decide +kernel
theorem turns : (List.range 128).all (fun key => key < 8 || turn key) = true := by decide +kernel

theorem duplicate (key : Nat) (bound : key < 32) : segment key = true :=
  List.all_eq_true.mp segments key (List.mem_range.mpr bound)

theorem rotation (key : Nat) (lower : 8 ≤ key) (upper : key < 128) :
    turn key = true := by
  have h := List.all_eq_true.mp turns key (List.mem_range.mpr upper)
  simpa [Nat.not_lt.mpr lower] using h

#print axioms segments
#print axioms turns
#print axioms duplicate
#print axioms rotation
end
end NiuePay.RemainingSelectors
