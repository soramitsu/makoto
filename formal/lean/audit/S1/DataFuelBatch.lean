import DataFuelExact

/-! Feed a sequence of calls from one stream. Each launch gets a
    fresh execution budget and passes its unused input to the next. -/
namespace Makoto.S1.Raw.Full.Goal.Cert.Octet
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

def batch : Nat → Calls.Oracle → Option (List Value × Calls.Oracle)
  | 0, input => some ([],input)
  | n+1, input => do
    let .success out := Calls.enter program 6 [] ⟨32,2⟩ 128 input | none
    let (tail,unused) ← batch n out.memory.input
    return (out.value :: tail,unused)

theorem batches (n : Nat) (input : Calls.Oracle) :
    batch n input = some ((List.range n).map (fun i => answer (input i)),fun i => input (i+n)) := by
  induction n generalizing input with
  | zero => rfl
  | succ n ih =>
    obtain ⟨out,run,val,rest⟩ := readerExact input
    rw [sameReader] at run
    simp only [batch,run]
    simp only [rest,val,ih,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    rw [List.range_succ_eq_map]
    simp only [List.map_cons,List.map_map,Function.comp_def,Calls.nextInput]
    rfl

#print axioms batches
end Makoto.S1.Raw.Full.Goal.Cert.Octet
