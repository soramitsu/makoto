/- Load the four-section PE32+ console images produced by the Windows recipes.
   A byte string is its length and the natural number packed little-endian. -/
import Raw

namespace Windows
namespace PE

private def preferred : Nat := 0x140000000

-- Slice only after checking the enclosing header, section or directory.
private def field (data offset length : Nat) : Nat :=
  (data >>> (8 * offset)) % (2^(8 * length))

private def ascii (s : String) : Nat :=
  s.toList.foldr (fun ch n => ch.toNat + 256 * n) 0

private structure Section where
  rva : Nat
  size : Nat
  rawEnd : Nat
  mappedEnd : Nat
  data : Nat

private def Section.contains (s : Section) (rva len : Nat) : Bool :=
  s.rva ≤ rva && rva + len ≤ s.rva + s.size

private def readSection (data size header minRVA minFile : Nat) (name : String)
    (flags : Nat) : Option Section := do
  let row := field data header 40
  let len := field row 8 4
  let rva := field row 12 4
  let raw := field row 16 4
  let off := field row 20 4
  guard (field row 0 8 == ascii name && field row 24 12 == 0 && field row 36 4 == flags)
  guard (0 < len && len ≤ raw && rva % 4096 == 0 && minRVA ≤ rva)
  guard (raw % 512 == 0 && off % 512 == 0 && minFile ≤ off && off + raw ≤ size)
  return ⟨rva, len, off + raw, rva + raw, field data off len⟩

-- One bit per RVA, including terminators. Import metadata and every loader
-- write must occupy disjoint, initialized bytes outside executable code.
private abbrev Loader := StateT Nat Option

private def claim (s : Section) (rva len : Nat) : Loader Nat := do
  guard (s.contains rva len)
  let mask := (2^len - 1) <<< rva
  let occupied ← get
  guard (occupied &&& mask == 0)
  set (occupied ||| mask)
  return field s.data (rva - s.rva) len

private abbrev Pointers := List (Nat × Val)

-- Each accepted table length determines one complete set of imports.
-- Each string must include its NUL within .rdata.
private def names (length : Nat) : Option (List (String × API)) :=
  let first := ("ExitProcess", API.exitProcess)
  let handle := ("GetStdHandle", API.getStdHandle)
  let output := ("WriteFile", API.writeFile)
  match length with
  | 32 => some [first, handle, output]
  | 48 => some [first, ("GetLastError", .getLastError), handle, ("ReadFile", .readFile), output]
  | 56 => some [first, ("GetProcessHeap", .getProcessHeap), handle, ("HeapAlloc", .heapAlloc),
                ("HeapFree", .heapFree), output]
  | 72 => some [first, ("GetLastError", .getLastError), ("GetProcessHeap", .getProcessHeap),
                handle, ("HeapAlloc", .heapAlloc), ("HeapFree", .heapFree), ("ReadFile", .readFile), output]
  | _ => none

private def imports (ro : Section) (dirs : Nat) : Loader Pointers := do
  let addr := field dirs 8 4
  let iat := field dirs 96 4
  let len := field dirs 100 4
  let expected ← liftM (names len)
  guard (field dirs 12 4 == 40)
  let desc ← claim ro addr 40
  let lookup := field desc 0 4
  guard (field desc 4 8 == 0 && field desc 16 4 == iat && field desc 20 20 == 0)
  guard (iat % 8 == 0 && lookup % 8 == 0)
  let dll ← claim ro (field desc 12 4) 13
  let foldCase := ascii "KERNEL32.DLL" ^^^ ascii "kernel32.dll"
  guard (dll ||| foldCase == ascii "kernel32.dll")
  let slots ← claim ro iat len
  let thunks ← claim ro lookup len
  guard (slots == thunks && field slots (len-8) 8 == 0)
  let mut ptrs : Pointers := []
  let mut offset := 0
  for _ in expected do
    let hint := field slots offset 8
    guard (ro.contains hint 3)
    let some (name, api) := expected.find? (fun (name, _) =>
      field ro.data (hint - ro.rva + 2) (name.length + 1) == ascii name) | failure
    let _ ← claim ro hint (name.length + 3)
    guard (!ptrs.any (fun (_, v) => v == .api api))
    ptrs := (preferred + iat + offset, Val.api api) :: ptrs
    offset := offset + 8
  guard (offset + 8 == len)
  return ptrs.reverse

private def relocations (text ro rw reloc : Section) (ptrs : Pointers) : Loader Pointers := do
  let mut result := ptrs
  let mut pos := 0
  -- A nonempty, four-byte aligned relocation block has at least 12 bytes.
  for _ in [:reloc.size / 12] do
    if pos == reloc.size then break
    guard (pos + 8 ≤ reloc.size)
    let page := field reloc.data pos 4
    let len := field reloc.data (pos+4) 4
    guard (page % 4096 == 0 && len ≥ 12 && len % 4 == 0 && pos + len ≤ reloc.size)
    for i in [8:len:2] do
      let item := field reloc.data (pos+i) 2
      if item == 0 && i+2 == len then continue  -- IMAGE_REL_BASED_ABSOLUTE padding
      let slot := page + item % 4096
      guard (item / 4096 == 10 && slot % 8 == 0) -- IMAGE_REL_BASED_DIR64
      let target ← claim (if slot < rw.rva then ro else rw) slot 8
      guard (preferred ≤ target)
      let rva := target - preferred
      guard (text.contains rva 1 || ro.contains rva 1 || rw.contains rva 1)
      result := result ++ [(preferred + slot, Val.image target)]
    pos := pos + len
  guard (pos == reloc.size)
  return result

private def pointers (text ro rw reloc : Section) (dirs : Nat) : Loader Pointers := do
  -- All data directories except import (1), base relocation (5) and import
  -- address table (12) are absent. In particular there are no TLS callbacks.
  guard (field dirs 0 8 == 0 && field dirs 16 24 == 0 && field dirs 48 48 == 0 &&
         field dirs 104 24 == 0)
  guard (field dirs 40 4 == reloc.rva && field dirs 44 4 == reloc.size)
  relocations text ro rw reloc (← imports ro dirs)

end PE
open PE

/-- Parse the exact linked file, including its machine, entry point, loaded
    sections, IAT and relocation records. Fetch always reads the linked text. -/
def loadPE (arm : Bool) (size data : Nat) : Option Image := do
  guard (64 ≤ size && size ≤ 65536 && data < 2^(8 * size))
  let nt := field data 60 4
  let table := nt + 24 + 240
  guard (field data 0 2 == ascii "MZ" && 64 ≤ nt && table + 160 ≤ size)
  let coff := field data nt 24
  guard (field coff 0 4 == ascii "PE" && field coff 4 2 == (if arm then 0xaa64 else 0x8664))
  guard (field coff 6 2 == 4 && field coff 8 12 == 0 && field coff 20 2 == 240 &&
         field coff 22 2 == 0x22)
  let opt := field data (nt+24) 240
  let entry := field opt 16 4
  let extent := field opt 56 4
  let headers := field opt 60 4
  guard (field opt 0 2 == 0x20b && field opt 24 8 == preferred && field opt 32 4 == 4096 &&
         field opt 36 4 == 512 && field opt 68 2 == 3 && field opt 70 2 == 0x8160 &&
         field opt 108 4 == 16)
  guard (headers % 512 == 0 && table + 160 ≤ headers && extent % 4096 == 0 && extent ≤ 65536)
  let text ← readSection data size table headers headers ".text" 0x60000020
  let ro ← readSection data size (table+40) text.mappedEnd text.rawEnd ".rdata" 0x40000040
  let rw ← readSection data size (table+80) ro.mappedEnd ro.rawEnd ".data" 0xc0000040
  let reloc ← readSection data size (table+120) rw.mappedEnd rw.rawEnd ".reloc" 0x42000040
  guard (reloc.rawEnd == size && reloc.mappedEnd ≤ extent && extent < reloc.mappedEnd + 4096)
  guard (text.contains entry 1 && (!arm || entry % 4 == 0))
  let (slots, _) ← (pointers text ro rw reloc (field opt 112 128)).run 0
  let base := preferred + text.rva
  return {
    arm, entry := preferred + entry, base
    code := fetch arm base text.size text.data
    sections := [(preferred + ro.rva, ro.size, ro.data), (preferred + rw.rva, rw.size, rw.data)]
    pointers := slots
  }

end Windows
