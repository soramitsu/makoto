import ControlRun
open Windows

-- One stderr byte followed by ExitProcess(1). The initial path reaches
-- WriteFile before any read, so the whole input is an arbitrary suffix.
private def fixture : Image where
  arm := true
  entry := 0
  base := 0
  code pc :=
    if pc = 0 then some ⟨4, [
      .set 31 (.lit (.stack 4080)), .set 0 (.lit .stderr), .set 1 (.lit (.image 16)),
      .set 2 (.lit (.num 1)), .set 3 (.lit (.stack 4092)), .set 4 (.lit (.num 0)),
      .set 30 (.lit (.image 4)), .jump (.lit (.api .writeFile))]⟩
    else if pc = 4 then some ⟨8, [.set 0 (.lit (.num 1)), .jump (.lit (.api .exitProcess))]⟩
    else none
  sections := [(16, 1, 65)]
  pointers := []

private def start := (beforeWrite fixture (initial fixture) 4096).getD (initial fixture)
private def first : WriteFrame := ⟨start, [[65]]⟩
private def children := (diagnosticNext fixture [] first).getD []
private def lookupFrame (i : Nat) := (first :: children)[i]?.getD first
private def program := some fixture

private theorem root : diagnosticRoot program {} [65] (lookupFrame 0) = true := by
  decide +kernel

private theorem closed : Covered program [] lookupFrame 4 0 4 := by
  have part := diagnosticRange (file := program.map normalized) (live := []) (get := lookupFrame)
    (size := 4) (start := 0) (rows := [[1,2,3]]) (by decide +kernel)
  have rest := diagnosticRange (file := program.map normalized) (live := []) (get := lookupFrame)
    (size := 4) (start := 1) (rows := [[],[],[]]) (by decide +kernel)
  have proof := joinDiagnostics part rest
  rw [normalizeFile] at proof
  exact proof

example (schedule : Scenario) (suffix : List Input) :
    let cfg := withWrites {} schedule
    Checks program {cfg with input := cfg.input ++ suffix}
      ⟨[], 1, writeOutput cfg [] 0 [[65]], []⟩ :=
  (diagnostic_of_graph root (by decide : 0 < 4) closed schedule).append suffix

-- Reject changes to entry, message, response order, coverage and live heap.
example : diagnosticRoot program {} [66] first = false := by decide +kernel
example : diagnosticRoot program {} [65] ⟨initial fixture, [[65]]⟩ = false := by decide +kernel
example : (diagnosticNext fixture [] {first with pending := [[66]]}).isNone = true := by
  decide +kernel
example : diagnosticCheck program [] lookupFrame 4 0 [[2,1,3]] = false := by decide +kernel
example : diagnosticCheck program [] lookupFrame 4 0 [[1,3]] = false := by decide +kernel
example : diagnosticCheck program [] lookupFrame 4 0 [[1,2,4]] = false := by decide +kernel
example : diagnosticCheck program [4] lookupFrame 4 1 [[],[],[]] = false := by decide +kernel

-- Lifting the allocation policy permits one allocation and no input.
example : allowedStep false 1 {start with pc := .api .readFile} = false := by decide +kernel
example : allowedStep true 0 {start with pc := .api .readFile} = true := by decide +kernel
example : allowedStep true 0 {start with pc := .api .heapAlloc} = false := by decide +kernel
example : allowedStep false 1 {start with pc := .api .heapAlloc} = true := by decide +kernel
example : allowedStep false 1 {start with pc := .api .heapAlloc, allocationAttempts := 1} = false := by
  decide +kernel
example : allocCheck program {} (.inr start) = true := by decide +kernel
example : allocCheck program {} (.inl ⟨[], 1, [65], []⟩) = false := by decide +kernel
example : workspaceResult [65] {failAllocationAt := some 1} = ⟨[], 36, [], []⟩ := by decide +kernel
example : workspaceResult [65] {allocationFails := true, failAfter := some 0} =
    ⟨[], 1, [], []⟩ := by decide +kernel
