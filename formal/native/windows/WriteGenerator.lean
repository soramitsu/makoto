/- Untrusted writer graph enumeration. The graph order follows discovery,
   independent of the hash table layout. -/
import WriteGraph
import PE

namespace Windows

-- Equality still compares every field, including stale bytes in packed memory.
local instance : Hashable WriteFrame where
  hash f := hash (f.state.pc.pack, f.state.regs, f.state.stack.bytes,
                  f.state.stack.tags, f.state.failed, f.pending)

-- The live stack usually starts more than 30,000 bits into the packed word.
-- Factor out whole zero nibbles to keep the emitted Lean source small.
private def packedLiteral (n : Nat) : String :=
  if n == 0 then "0" else
  let zeros := (n ^^^ (n-1)).log2
  let shift := if zeros < 64 then 0 else zeros / 4 * 4
  let top := n >>> shift
  let hex := "0x" ++ String.ofList (Nat.toDigitsCore 16 (top.log2 / 4 + 1) top [])
  if shift == 0 then hex else s!"({hex} <<< {shift})"

private def storageLiteral (mem : Storage) : String :=
  "{bytes := " ++ packedLiteral mem.bytes ++ ", tags := " ++ packedLiteral mem.tags ++
    ", blockIds := " ++ packedLiteral mem.blockIds ++ "}"

private def frameLiteral (f : WriteFrame) : String :=
  let s := f.state
  let blocks := s.allocations.map fun (id, size, mem) =>
    s!"({id}, {size}, {storageLiteral mem})"
  "({state := {pc := " ++ reprStr s.pc ++ ", regs := " ++ packedLiteral s.regs ++
    ", stack := " ++ storageLiteral s.stack ++ ", failed := " ++ toString s.failed ++
    (if s.out.isEmpty then "" else s!", out := {s.out}") ++
    (if s.err.isEmpty then "" else s!", err := {s.err}") ++
    (if s.consumed == 0 then "" else s!", consumed := {s.consumed}") ++
    (if s.writeCalls == 0 then "" else s!", writeCalls := {s.writeCalls}") ++
    (if s.lastError.isNone then "" else s!", lastError := {repr s.lastError}") ++
    (if s.allocationAttempts == 0 then "" else s!", allocationAttempts := {s.allocationAttempts}") ++
    (if blocks.isEmpty then "" else ", allocations := [" ++ String.intercalate ", " blocks ++ "]") ++
    "}, pending := " ++ toString f.pending ++ "} : WriteFrame)"

/-- Enumerate the initial frame and every distinct post-write frame. Print
    frame and edge counts, then optionally one line per frame with zero-based
    child indices in response order, a tab and the Lean literal. -/
def enumerateFrames (root : WriteFrame) (next : WriteFrame → Option (List WriteFrame))
    (emit : Bool) : IO Unit := do
  let mut seen : Std.HashMap WriteFrame Nat := {(root, 0)}
  let mut frames := #[root]
  let mut children : Array (Array Nat) := #[]
  let mut edges := 0
  let mut i := 0
  while h : i < frames.size do
    let f := frames[i]
    let some replies := next f | throw (IO.userError s!"writer transition refused at frame {i}")
    edges := edges + replies.length
    let mut indices := #[]
    for child in replies do
      let index := frames.size
      let (previous, updated) := seen.getThenInsertIfNew? child index
      seen := updated
      if previous.isNone then frames := frames.push child
      if emit then indices := indices.push (previous.getD index)
    if emit then children := children.push indices
    i := i + 1
  IO.println s!"{frames.size} {edges}"
  if emit then
    for frame in frames, indices in children do
      IO.println (String.intercalate " " (indices.toList.map toString) ++ "\t" ++ frameLiteral frame)

def generateWrites (file : Option Image) (chunks : List (List Nat)) (emit : Bool) : IO Unit := do
  let some p := file | throw (IO.userError "writer PE refused")
  let next := fun (f : WriteFrame) => do
    let s := f.state
    let .image _ := s.pc | none
    guard (s == {pc := s.pc, regs := s.regs, stack := s.stack, failed := s.failed})
    writeNext p f
  enumerateFrames ⟨initial p, chunks⟩ next emit

end Windows
