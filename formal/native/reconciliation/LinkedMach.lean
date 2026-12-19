import Std

/-!
Independent reader for the thin Darwin ARM64 chain image. Addresses are
unslid, and offsets in the code segment are relative to 0x100000000.
Accept only this command sequence and layout. The UUID, signature bytes
and paths in the string table may differ between rebuilds. Neither the
OS loader nor the authenticity of a signature is modeled.
-/
namespace NiuePay.Mach
set_option autoImplicit false
set_option maxRecDepth 16384

abbrev Reader := Nat → Nat

-- A page literal encodes consecutive bytes, least significant first.
def unpack (pages : Reader) (i : Nat) := (pages (i / 4096) >>> (8 * (i % 4096))) % 256

def u32 (f : Reader) (p : Nat) :=
  f p + 256 * (f (p+1) + 256 * (f (p+2) + 256 * f (p+3)))

def u64 (f : Reader) (p : Nat) := u32 f p + 4294967296 * u32 f (p+4)

def words (f : Reader) (offset n : Nat) :=
  (List.range n).map fun i => u32 f (offset + 4*i)

def bytes (f : Reader) (p : Nat) (expected : List Nat) : Bool :=
  (List.range expected.length).map (fun i => f (p+i)) == expected

def name (f : Reader) (p : Nat) (s : String) :=
  bytes f p (s.toList.map Char.toNat ++ [0])

def base := 0x100000000
def first := 0x3080
def adapter := 0x1098c
def batch := 0x449d0
def panic := 0x45b78

-- Check every command's kind and size, including commands whose contents
-- are irrelevant here. This excludes encrypted images and chained fixups.
def commands (f : Reader) : List (Nat × Nat) → Nat → Bool
  | [], p => p == 2056
  | (op, size)::xs, p =>
    u32 f p == op && u32 f (p+4) == size && commands f xs (p+size)

def header (f : Reader) : Bool :=
  words f 0 8 == [0xfeedfacf, 0x0100000c, 0, 2, 17, 2024, 0xa00085, 0] &&
  commands f [(25,72), (25,712), (25,232), (25,552), (25,72),
    (0x80000022,48), (2,24), (11,80), (14,32), (27,24), (50,32),
    (42,16), (0x80000028,24), (12,56), (38,16), (41,16), (29,16)] 32

def segment (f : Reader) (p : Nat) (label : String)
    (vm size file extent prot sections flags : Nat) : Bool :=
  name f (p+8) label && u64 f (p+24) == vm && u64 f (p+32) == size &&
  u64 f (p+40) == file && u64 f (p+48) == extent &&
  words f (p+56) 4 == [prot, prot, sections, flags]

def mapping (f : Reader) (len : Nat) : Bool :=
  533048 ≤ len && len ≤ 0x84000 &&
  segment f 32 "__PAGEZERO" 0 base 0 0 0 0 0 &&
  segment f 104 "__TEXT" base 0x5c000 0 0x5c000 5 8 0 &&
  segment f 816 "__DATA_CONST" (base+0x5c000) 0x4000 0x5c000 0x4000 3 2 16 &&
  segment f 1048 "__DATA" (base+0x60000) 0x4000 0x60000 0x4000 3 6 0 &&
  segment f 1600 "__LINKEDIT" (base+0x64000) 0x20000 0x64000 (len-0x64000) 1 0 0 &&
  name f 176 "__text" && name f 192 "__TEXT" &&
  u64 f 208 == base + 0x838 && u64 f 216 == 0x49920 &&
  words f 224 8 == [0x838, 2, 0, 0, 0x80000400, 0, 0, 0] &&
  -- No relocation records in any section, dynamic relocation arrays or
  -- data-in-code ranges. Only the classic dyld streams can supply fixups.
  [176,256,336,416,496,576,656,736,888,968,1120,1200,1280,1360,1440,1520].all
    (fun p => u32 f (p+60) == 0) &&
  u32 f 1812 == 0 && u32 f 1820 == 0 && u32 f 2036 == 0 &&
  u32 f 2048 + u32 f 2052 == len

-- Read each selected nlist_64, including its section, type and dynamic
-- string-table offset. Its name must include a terminator inside strsize.
def symbol (f : Reader) (i typ addr : Nat) (s : String) : Bool :=
  let atRecord := 412600 + 16*i
  let index := u32 f atRecord
  i < 3029 && u32 f (atRecord+4) == 256+typ && u64 f (atRecord+8) == base+addr &&
  index + s.toList.length < u32 f 1740 && name f (461648+index) s

def symbols (f : Reader) : Bool :=
  words f 1728 3 == [412600,3029,461648] && 461648 + u32 f 1740 ≤ u32 f 2048 &&
  symbol f 15 14 first "__RNCNvNtCshXqY3UYjyfD_4main6corpus3runs_0B5_" &&
  symbol f 30 14 adapter "__RNvNtNtCshXqY3UYjyfD_4main6corpus3ffi12record_batch" &&
  symbol f 2951 15 batch "_makoto_23niue_fee_reconciliation_14reconciliation_record_batch" &&
  symbol f 475 14 panic "__RINvNtCsgtPOCBgevO_4core9panicking13assert_failedTyhEBL_ECshXqY3UYjyfD_4main"

-- Only positive function deltas and fixup operands of at most three
-- ULEB128 bytes occur in these images. Reject nonminimal encodings.
def uleb (f : Reader) (p : Nat) : Option (Nat × Nat) := do
  let a := f p
  if a < 128 then return (a, p+1)
  let b := f (p+1)
  guard (b ≠ 0)
  if b < 128 then return (a-128 + b*128, p+2)
  let c := f (p+2)
  guard (0 < c ∧ c < 128)
  return (a-128 + (b-128)*128 + c*16384, p+3)

-- A strictly increasing sequence, starting at the text segment base.
-- Check each entry and its immediate successor in the start table.
def boundary (i offset : Nat) : Bool :=
  match i with
  | 15 => offset == first
  | 16 => offset == first + 4*281
  | 30 => offset == adapter
  | 31 => offset == adapter + 4*77
  | 477 => offset == batch
  | 478 => offset == batch + 4*989
  | 484 => offset == panic
  | 485 => offset == panic + 36
  | _ => true

def startsAux (f : Reader) : Nat → Nat → Nat → Bool
  | 0, p, _ => p == 412592 && u64 f p == 0
  | fuel+1, p, prev =>
    match uleb f p with
    | none => false
    | some (delta, next) =>
      let here := prev + delta
      0 < delta && next ≤ 412592 && 0x838 ≤ here && here < 0x4a158 &&
      here % 4 == 0 && boundary (561-fuel) here && startsAux f fuel next here

def starts (f : Reader) : Bool :=
  words f 2016 2 == [411704,896] && startsAux f 562 411704 0

-- Check every direct BL and its destination by the instruction's own PC.
-- All links in these two callers are forward.
def calls (f : Reader) (entry n : Nat) : List (Nat × Nat) :=
  (List.range n).filterMap fun i =>
    let pc := entry + i*4
    let w := u32 f pc
    if w >>> 26 = 0x25 then
      some (i, if w % 67108864 < 33554432 then pc + (w % 67108864)*4 else 0)
    else none

def sites := [19, 33, 47, 62, 77, 93, 109, 124, 139, 155, 171, 187, 203, 219, 235, 251]

def links (f : Reader) : Bool :=
  calls f first 281 == (sites.map fun i => (i, adapter)) ++ [(280,panic)] &&
  calls f adapter 77 == [(71,batch)]

end NiuePay.Mach
