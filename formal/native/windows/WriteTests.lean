import WriteProof
import WriteIndexed
open Windows

-- One ARM64 write of a single byte. The graph must include failure,
-- a successful zero-progress return and a successful one-byte return.
private def fixture : Image where
  arm := true
  entry := 0
  base := 0
  code pc :=
    if pc = 0 then some ⟨4, [
      .set 31 (.lit (.stack 4080)), .set 0 (.lit .stdout), .set 1 (.lit (.image 16)),
      .set 2 (.lit (.num 1)), .set 3 (.lit (.stack 4092)), .set 4 (.lit (.num 0)),
      .set 30 (.lit (.image 4)), .jump (.lit (.api .writeFile))]⟩
    else if pc = 4 then some ⟨8, [.set 0 (.lit (.num 0)), .jump (.lit (.api .exitProcess))]⟩
    else none
  sections := [(16, 1, 65)]
  pointers := []

private def root : WriteFrame := ⟨initial fixture, [[65]]⟩
private def children := (writeNext fixture root).getD []
private def graph := root :: children

example : children.length = 3 := by decide +kernel
example (cfg : Scenario) :
    Checks (some fixture) cfg ⟨writeOutput cfg [] 0 [[65]], 0, [], []⟩ :=
  writes_of_graph (frames := graph) (by decide +kernel) cfg

-- Missing the root or any response, or changing the specified byte,
-- leaves the closure condition false.
example : graphOk (some fixture) [[65]] children = false := by decide +kernel
example : graphOk (some fixture) [[65]] (root :: children.tail) = false := by decide +kernel
example : graphOk (some fixture) [[65]] (graph.eraseIdx 2) = false := by decide +kernel
example : graphOk (some fixture) [[65]] (graph.eraseIdx 3) = false := by decide +kernel
example : graphOk (some fixture) [[66]] graph = false := by decide +kernel
example : (writeNext fixture {root with pending := [[66]]}).isNone = true := by decide +kernel

-- Independently replay the same graph in two batches using child indices.
-- Deliberately return the last frame for every index beyond the table.
-- Even if the proposed frame is right, an out-of-range index must fail.
private def selectFrame (i : Nat) := graph[i]?.getD (children[2]?.getD root)
private def table := frameRange selectFrame 0 4
private def image := (some fixture).map normalized

private theorem firstPart : framePart image table (frameRange selectFrame 0 1) = true :=
  checkedRange (file := image) (get := selectFrame) (size := 4) (start := 0)
    (rows := [[1,2,3]]) (by decide +kernel)

private theorem lastPart : framePart image table (frameRange selectFrame 1 3) = true :=
  checkedRange (file := image) (get := selectFrame) (size := 4) (start := 1)
    (rows := [[],[],[]]) (by decide +kernel)

example : graphOk (some fixture) [[65]] table = true := by
  rw [graphOk, Bool.and_eq_true]
  have checked := joinRange firstPart lastPart
  rw [image, normalizeFile] at checked
  exact ⟨by decide +kernel, checked⟩

example : checkRange image selectFrame 4 0 [[2,1,3]] = false := by decide +kernel
example : checkRange image selectFrame 4 0 [[1,2]] = false := by decide +kernel
example : checkRange image selectFrame 4 0 [[1,2,2]] = false := by decide +kernel
example : checkRange image selectFrame 4 0 [[1,2,4]] = false := by decide +kernel
example : checkRange none selectFrame 4 0 [] = false := by decide +kernel

-- A transient fault skips only the rest of the current chunk. A total
-- byte budget counts output from earlier calls, even across chunk boundaries.
example : writeOutput { writes := [.limit 1, .failure] } [] 0 [[1,2,3],[4,5]] = [1,4,5] := by
  decide +kernel
example : writeOutput { writes := [.limit 0, .limit 1] } [] 0 [[1,2,3],[4,5]] = [4,5] := by
  decide +kernel
example : writeOutput { writeLimit := 1, failAfter := some 4 } [] 0 [[1,2,3],[4,5]] = [1,2,3,4] := by
  decide +kernel
