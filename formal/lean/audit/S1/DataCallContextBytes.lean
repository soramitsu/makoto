import DataCallContextTracks
import DataCertSteps

/-! Encode the complete exchange program and check its canonical bytes.
    It returns the array with exchanged entries at depth one. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Exchange
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

def wire : List UInt8 :=
  match Windows.CoreBytes.encode 256 (Schema.encode program) with
  | some (n,x) => Cert.Steps.unpack n x
  | none => []

theorem decoded : decodeAt 256 wire = some program := by evaluate

def observed : Result → Option (Nat × List Value)
  | .success out => some (out.state.ticks,out.memory.live.store.locals)
  | .rejected .. => none

def expected : List Value :=
  [.node .array [number 9 .U8,number 7 .U8],number 0 .Usize,number 1 .Usize]

theorem exchanged :
    observed (entryAt 256 wire 1 values ⟨4,1⟩ 4) = some (4,expected) := by
  rw [entryRead decoded]
  cbv

/-- No semantic, proof-row or invariant premise remains. Inputs and program
    are fixed. Machine fuel and both budgets remain arbitrary. -/
theorem certified (b : Budget) (n : Nat) :
    (∀ q, Represents wire q ↔ q = program) ∧
    ((∃ out, entryAt 256 wire 1 values b n = .success out ∧ Ensures program 1 values b n out ∧
        Lengths program caller values out) ∨
      ∃ why i ticks, entryAt 256 wire 1 values b n = .rejected why i ticks ∧
        why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit]) := by
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  refine Separation.fromBytes (points := [call]) (code := code) decoded accepted rfl rfl admissible ?_
    (fun _ m begins => tracks m begins)
  intro a mem
  obtain rfl := List.mem_singleton.mp mem
  exact valid

theorem missing [Meaning] : ¬ Point.Valid {call with rows := []} program := by
  rintro ⟨f,_,here,_,made,_⟩
  cases here
  contradiction

def overlap : Point :=
  {call with sym := {cur := [none,some (.int 0),some (.int 0)]}, rows := [.bin .ne (.int 0) (.int 0)]}

/-- The alias control still regenerates the row. Validity rejects it. -/
theorem invalid [Meaning] :
    generate caller overlap.sym overlap.args = some overlap.rows ∧ ¬ overlap.Valid program := by
  refine ⟨rfl,?_⟩
  rintro ⟨_,_,_,_,_,rows,_⟩
  have bad := rows (seed program []) (by simp [overlap]) (by simp [overlap])
    (.bin .ne (.int 0) (.int 0)) (by simp [overlap])
  exact bad rfl

#print axioms decoded
#print axioms exchanged
#print axioms certified
#print axioms missing
#print axioms invalid

end Makoto.S1.Raw.Full.Calls.Separation.Exchange
