import LocalCSource
open NativeProof.LocalCSource
def lines : File := cSource% "lines.c"
theorem boundary : lines = List.replicate 63 "a" ++ ["\tline 64   ", "", "line 66"] := by rfl
run_cmd do checkNativeProofAxioms ``boundary
