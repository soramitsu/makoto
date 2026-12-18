import LocalOutputBuffer

/-!
Read the disposable binary trace twice, once for the bytes read from
the destination and once for the arguments to the observer. Open and
close are shared. Each write must be followed by a separate observation.
Do not infer the second tag, descriptor, length or bytes from the first.

Layout of a packed operation, from the low end: 18 route bits, 13 length
bits, a terminal LF bit and the sentinel-terminated payload. An event
may end a line, but the selected formats never put an LF in the middle.
-/
namespace NativeProof.LocalSubmissionRead

def route (n : Nat) := n % 262144
def width (n : Nat) := n / 262144 % 8192
def ending (n : Nat) := n / 2147483648 % 2
def payload (n : Nat) := n / 4294967296

def decode (raw : ByteArray) (hook : Bool) : Option (List Nat) := do
  let mut pos := 0
  let mut pending := false
  let mut result := []
  for _ in [:raw.size / 5 + 1] do
    if pos = raw.size then break
    if pos + 5 > raw.size then return ← none
    let op := raw[pos]!.toNat
    let fd := raw[pos+1]!.toNat
    let d := raw[pos+2]!.toNat
    let size := raw[pos+3]!.toNat + 256 * raw[pos+4]!.toNat
    pos := pos + 5
    if size > 4096 || pos + size > raw.size then return ← none
    let reported := op == 'o'.toNat
    if reported != pending || fd == 0 then return ← none
    let code ← match op with
      | 119 => some 0 -- w
      | 97 => some 1 -- a
      | 99 => some 3 -- c
      | 112 | 115 | 116 | 98 | 111 => some 2 -- p, s, t, b, o
      | _ => none
    if code != 2 && size != 0 then return ← none
    if op == 't'.toNat && size != 1 then return ← none
    pending := code == 2 && !reported
    if code != 2 || reported == hook then
      let h := if fd == 2 then 0 else fd
      let data := ((raw.extract pos (pos+size)).data.toList.map UInt8.toNat)
      if 10 ∈ data.dropLast then return ← none
      let lf := if data.getLast? == some 10 then 1 else 0
      let word := code + 4*(d + 256*h)
      result := (word + 262144*(size + 8192*(lf + 2*LocalWireBytes.pack data))) :: result
    pos := pos + size
  if pending || pos != raw.size then none else some result.reverse

open Lean Elab Term in
private def readTrace (name : String) (hook : Bool) : TermElabM Expr := do
  let raw ← IO.FS.readBinFile name
  let some ns := decode raw hook | throwError "invalid stdio trace"
  -- Bound the depth of the generated term without dropping a suffix.
  let mut chunks := []
  let mut rest := ns
  for _ in [:(ns.length + 511) / 512] do
    let part ← Meta.mkListLit (mkConst ``Nat) ((rest.take 512).map mkRawNatLit)
    chunks := part :: chunks
    rest := rest.drop 512
  unless rest.isEmpty do throwError "incomplete stdio input"
  let ty := mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)
  let blocks ← Meta.mkListLit ty chunks.reverse
  Meta.mkAppM ``List.flatten #[blocks]

open Lean Elab Term in
elab "stdioCalls% " path:str : term => readTrace path.getString false
open Lean Elab Term in
elab "stdioHooks% " path:str : term => readTrace path.getString true

private def sample (xs : List UInt8) := decode ⟨xs.toArray⟩

theorem controls :
    let pair : List UInt8 := [116, 2, 65, 1, 0, 10, 111, 2, 65, 1, 0, 10]
    let changed : List UInt8 := [116, 2, 65, 1, 0, 10, 111, 1, 82, 1, 0, 10]
    sample pair false = sample pair true ∧
    sample pair false ≠ none ∧ sample changed false ≠ sample changed true ∧
    sample [116, 2, 65, 1, 0, 10] false = none ∧
    sample [111, 2, 65, 1, 0, 10] true = none ∧
    sample [97, 4, 80, 1, 0, 10] false = none ∧
    sample [99, 3, 80] false = none := by decide +kernel

run_cmd checkNativeProofAxioms ``controls

end NativeProof.LocalSubmissionRead
