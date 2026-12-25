import SemanticsFlagHeap
import SemanticsFlagQuick
import TrajectoryRefl

/-! Every run of the five decoders on named blocks, by kernel evaluation of
their LLVM text. Register words, the sizes of the old strings, the scratch
integer and every other feature stay symbolic. A list ranges over each value
that decides a branch: the feature bit, the tag of the old exception, the
reply of `llvm.objectsize`, the exception level and, for the T32 decoder, the
execution state. -/
namespace NiuePay.SemanticsFlagRuns
open SemanticsFlagMachine SemanticsFlagImage SemanticsFlagHeap
open SemanticsFlagQuick (tidy tidy_is quick quick_is ascends perform perform_is four both by0 by1)
open SemanticsMachine (Word Val Res Ty Cmp need integer pointer)
set_option autoImplicit false
set_option maxRecDepth 65536

abbrev Cfinv := "zdecode_cfinv_aarch64_instrs_integer_flags_cfinv"
abbrev Axflag := "zdecode_axflag_aarch64_instrs_integer_flags_axflag"
abbrev Xaflag := "zdecode_xaflag_aarch64_instrs_integer_flags_xaflag"
abbrev PanA1 := "zdecode_aarch32_instrs_SETPAN_A1enc_A_txt"
abbrev PanT1 := "zdecode_aarch32_instrs_SETPAN_T1enc_A_txt"

def steps : Nat := 400
def depth : Nat := 12

abbrev Below (known : Bool) (n : Nat) : Target Blocks Ref Piece := execute (blocks slotLimit heapLimit known) program steps n
abbrev Reply := Res (Option (Val Ref) × Blocks)

def Run (known : Bool) (name : String) (x : Word) (s : Blocks) : Reply := Below known depth name [.val (.int x)] s

/-- The labels of every function ascend. -/
theorem ascending : program.all (fun f => ascends f.parts) = true := by kernel_refl

/-- `Run` in the form that the kernel evaluates. -/
noncomputable def Swift (known : Bool) (name : String) (x : Word) (s : Blocks) : Reply :=
  tidy s fun s => perform (quick slotLimit heapLimit known) program steps depth name [.val (.int x)] s

theorem swift : Swift = Run := by
  funext known name x s
  exact (tidy_is ..).trans (by rw [quick_is,perform_is _ ascending]; rfl)

/-- One feature with a given value. -/
def set1 (f : Nat → Word) (n : Nat) (b : Bool) : Nat → Word := fun i => bif i.beq n then bit b else f i

/-- An exception record with a unit payload, as the throwing code stores it. -/
def notice (tag : Nat) : List Field := [⟨8,.int .i32,.word 0⟩,⟨0,.int .i32,.word (BitVec.ofNat 64 tag)⟩]

/-- The heap after a throw: both old strings are freed and a new object holds
a copy of string constant `k`. -/
def thrown (k : Nat) : List (Option Area) := [none,none,some ⟨width k,16,literal k,false⟩]

def dead (k : Nat) : List (Option Area) := List.replicate k none
def extra (tag : Nat) : Nat := bif tag == 2 || tag == 5 then 2 else 0
def zero : Option (Val Ref) := some (.int 0)

section
variable (c z v n el el0 pan event cond it thumb nrw pend : Word) (scratch : Int) (f : Nat → Word) (n0 n1 : Nat)
  (x : Word)

/-! ### The A64 decoders -/

theorem cfinv_on (e : List Field) (os : List (Option Area)) (known : Bool) :
    Run known Cfinv x (image c z v n el el0 pan event cond it thumb nrw pend e scratch (set1 f 108 true) 0 [] [] os) =
      .ok (zero,image ((c ^^^ 18446744073709551615) &&& 1) z v n el el0 pan event cond it thumb nrw pend e 108
        (set1 f 108 true) 0 [0,19] (dead 29) os) := by
  apply by0
  rw [← swift]
  kernel_refl

theorem axflag_on (e : List Field) (os : List (Option Area)) (known : Bool) :
    Run known Axflag x (image c z v n el el0 pan event cond it thumb nrw pend e scratch (set1 f 131 true) 0 [] [] os) =
      .ok (zero,image (c &&& ((v ^^^ 18446744073709551615) &&& 1)) (z ||| v) 0 0 el el0 pan event cond it thumb nrw
        pend e 131 (set1 f 131 true) 0 [0,1,2,3,19] (dead 40) os) := by
  apply by0
  rw [← swift]
  kernel_refl

theorem xaflag_on (e : List Field) (os : List (Option Area)) (known : Bool) :
    Run known Xaflag x (image c z v n el el0 pan event cond it thumb nrw pend e scratch (set1 f 131 true) 0 [] [] os) =
      .ok (zero,image (c ||| z) (z &&& c) (((c ^^^ 18446744073709551615) &&& 1) &&& z)
        (((c ^^^ 18446744073709551615) &&& 1) &&& ((z ^^^ 18446744073709551615) &&& 1))
        el el0 pan event cond it thumb nrw pend e 131 (set1 f 131 true) 0 [0,1,2,3,19] (dead 46) os) := by
  apply by0
  rw [← swift]
  kernel_refl

theorem cfinv_off : ([false,true].map fun known => (List.range 8).map fun tag =>
      Run known Cfinv x (image c z v n el el0 pan event cond it thumb nrw pend (record tag) scratch (set1 f 108 false) 0
        [] [] (strings n0 n1 tag))) =
    [false,true].map fun _ => (List.range 8).map fun tag =>
      .ok (zero,image c z v n el el0 pan event cond it thumb nrw 1 (notice 6) 108 (set1 f 108 false) 2
        [10,19,26,27] (dead (34 + extra tag)) (thrown 12)) := by
  refine both ?_ ?_ <;>
  · apply by1
    rw [← swift]
    kernel_theorem

theorem axflag_off : ([false,true].map fun known => (List.range 8).map fun tag =>
      Run known Axflag x (image c z v n el el0 pan event cond it thumb nrw pend (record tag) scratch (set1 f 131 false) 0
        [] [] (strings n0 n1 tag))) =
    [false,true].map fun _ => (List.range 8).map fun tag =>
      .ok (zero,image c z v n el el0 pan event cond it thumb nrw 1 (notice 6) 131 (set1 f 131 false) 2
        [10,19,26,27] (dead (34 + extra tag)) (thrown 13)) := by
  refine both ?_ ?_ <;>
  · apply by1
    rw [← swift]
    kernel_theorem

theorem xaflag_off : ([false,true].map fun known => (List.range 8).map fun tag =>
      Run known Xaflag x (image c z v n el el0 pan event cond it thumb nrw pend (record tag) scratch (set1 f 131 false) 0
        [] [] (strings n0 n1 tag))) =
    [false,true].map fun _ => (List.range 8).map fun tag =>
      .ok (zero,image c z v n el el0 pan event cond it thumb nrw 1 (notice 6) 131 (set1 f 131 false) 2
        [10,19,26,27] (dead (34 + extra tag)) (thrown 14)) := by
  refine both ?_ ?_ <;>
  · apply by1
    rw [← swift]
    kernel_theorem

/-! ### The A32 decoder -/

/-- SETPAN has no effect at EL0. -/
def panned (el : Nat) (pan x : Word) : Word := if el = 0 then pan else x
def panWrites (el : Nat) : List Nat := if el = 0 then [19] else [6,19]

theorem a1_on (e : List Field) (os : List (Option Area)) (known : Bool) : ((List.range 4).map fun el =>
      Run known PanA1 x (image c z v n (BitVec.ofNat 64 el) 0 pan event cond it thumb nrw pend e scratch
        (set1 f 51 true) 0 [] [] os)) =
    (List.range 4).map fun el =>
      .ok (zero,image c z v n (BitVec.ofNat 64 el) 0 (panned el pan x) event cond it thumb nrw pend e 51
        (set1 f 51 true) 0 (panWrites el) (dead 32) os) := by
  refine four ?_ ?_ ?_ ?_ <;>
  · apply by0
    rw [← swift]
    kernel_theorem

theorem a1_off : ([false,true].map fun known => (List.range 8).map fun tag =>
      Run known PanA1 x (image c z v n el el0 pan event cond it thumb nrw pend (record tag) scratch (set1 f 51 false) 0
        [] [] (strings n0 n1 tag))) =
    [false,true].map fun _ => (List.range 8).map fun tag =>
      .ok (zero,image c z v n el el0 pan event cond it thumb nrw 1 (notice 6) 51 (set1 f 51 false) 2
        [10,19,26,27] (dead (35 + extra tag)) (thrown 15)) := by
  refine both ?_ ?_ <;>
  · apply by1
    rw [← swift]
    kernel_theorem
end

#print axioms ascending
#print axioms swift
#print axioms cfinv_on
#print axioms axflag_on
#print axioms xaflag_on
#print axioms cfinv_off
#print axioms axflag_off
#print axioms xaflag_off
#print axioms a1_on
#print axioms a1_off
end NiuePay.SemanticsFlagRuns
