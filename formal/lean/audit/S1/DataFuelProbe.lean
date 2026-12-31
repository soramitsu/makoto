import DataFuelCalls
import DataCertSteps

/-! The nested example needs exactly one unit per input byte.
    A direct call with 300 source files exercises the old 256
    limit and the new length bound on the same canonical Core. -/
namespace Makoto.S1.Raw.Fuel.Probe
open Schema Full Goal
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem tight : (jsonAt 4 [91,91,48,93,93]).isNone ∧
    (jsonAt 5 [91,91,48,93,93]).isSome := by decide +kernel

theorem malformed : (jsonAt 4 [91,48,44,93]).isNone ∧
    (jsonAt 3 [48,48]).isNone ∧
    (jsonAt 8 [123,34,97,34,58,48,125]).isSome ∧
    (jsonAt 16 [123,34,97,34,58,48,44,34,97,34,58,49,125]).isNone := by decide +kernel

theorem reconstruction :
    let bytes : List UInt8 := 49 :: List.replicate 20 48
    (jsonAt bytes.length bytes).isSome ∧
    (Windows.CoreBytes.encode bytes.length (.nat (10^20))).isNone ∧
    (decodeAll bytes).isNone := by decide +kernel

def loc : Span := ⟨0,0,1⟩

def function (name : String) (body : Block) : Func :=
  ⟨⟨"main",name⟩,true,false,false,false,[],[],.Unit,[],[],[],none,[],[],some body,none,false,loc⟩

def sample (count : Nat) : Program :=
  let files := (List.range count).map (fun i => s!"src{i}.mkt")
  let callee := function "callee" [⟨.Return none,0,loc⟩]
  let caller := function "caller" [⟨.Call none (.Fn 0) [] [],0,loc⟩,⟨.Return none,1,loc⟩]
  ⟨"sample",files,[],[],[],[],[callee,caller],[],some 1⟩

private def fail {α : Type} (s : String) : IO α := throw (IO.userError s)

def trial (count : Nat) (fixed : Bool) : IO Unit := do
  let some (n,x) := Windows.CoreBytes.encode 32 (Schema.encode (sample count)) | fail "encode"
  let bytes := Cert.Steps.unpack n x
  let some p := decodeAt bytes.length bytes | fail "length"
  unless p.files.length == count && p.fns.length == 2 && Calls.accepts Calls.values p do
    fail "decoded calls"
  unless (decode bytes).isSome == fixed && (decodeAll bytes).isSome &&
      (decodeAt (bytes.length+27) bytes).isSome do fail "budget"
  let .success _ := Calls.entryAt bytes.length bytes 1 [] ⟨64,4⟩ 200 | fail "call"
  let .rejected .invalid 0 0 := Calls.entryAt 0 bytes 1 [] ⟨64,4⟩ 200 | fail "zero fuel"
  if (decodeAll (bytes.dropLast)).isSome || (decodeAll (bytes ++ [48])).isSome ||
      (decodeAll (bytes.set 0 91)).isSome then fail "invalid Core"
  IO.println s!"Checked direct call with file count {count} at {bytes.length} bytes, fixed reader {fixed}."

#print axioms tight
#print axioms malformed
#print axioms reconstruction
end Makoto.S1.Raw.Fuel.Probe

def main : IO Unit := do
  Makoto.S1.Raw.Fuel.Probe.trial 1 true
  Makoto.S1.Raw.Fuel.Probe.trial 300 false
