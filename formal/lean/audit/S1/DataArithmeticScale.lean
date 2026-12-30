import DataArithmeticBand

/-! Propagate ranges through addition, subtraction, products by
    signed constants, and remainders with positive literal moduli. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Bands
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def inferBand (s : Table) : Term → Option Band
  | .int k => some ⟨k,k⟩
  | .bin .add a b => return (← inferBand s a).plus (← inferBand s b)
  | .bin .sub a b => return (← inferBand s a).minus (← inferBand s b)
  | .bin .mul a (.int k) => return (← inferBand s a).scale k
  | .bin .mul (.int k) a => return (← inferBand s a).scale k
  | .bin .mod _ (.int k) => if 0 < k then some ⟨0,k-1⟩ else none
  | t => s.lookup t

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {s : Table}
    {a t : Term} {b : Band}

theorem inferred (known : Sound p ρ s) (ok : inferBand s t = some b) :
    encloses b (t.val p ρ).num := by
  fun_induction inferBand s t generalizing b
  · cases ok
    simp [encloses]
  · rename_i left right
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,l,_,r,rfl⟩ := ok
    have x := left l
    have y := right r
    simp only [Term.valBin,Image.numInt,numeric,encloses,Band.plus] at *
    omega
  · rename_i left right
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,l,_,r,rfl⟩ := ok
    have x := left l
    have y := right r
    simp only [Term.valBin,Image.numInt,numeric,encloses,Band.minus] at *
    omega
  · rename_i ih
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,l,rfl⟩ := ok
    exact scaled (ih l) _
  · rename_i ih
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,l,rfl⟩ := ok
    rw [Term.valBin,Image.numInt,Term.valInt,Image.numInt]
    simp only [numeric]
    rw [Int.mul_comm]
    exact scaled (ih l) _
  · rename_i pos
    cases ok
    simp only [encloses,Term.valBin,Term.valInt,Image.numInt,numeric]
    exact ⟨Int.emod_nonneg _ (Int.ne_of_gt pos),Int.le_sub_one_of_lt (Int.emod_lt_of_pos _ pos)⟩
  · contradiction
  exact known _ _ ok

#print axioms inferred
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Bands
