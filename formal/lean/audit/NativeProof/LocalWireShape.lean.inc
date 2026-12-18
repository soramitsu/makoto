import LocalWireReader

/-!
Choose the field types from the log and the first byte of each record.
The same B and E tags have different meanings in the two streams. A
candidate's trailing key bytes are decimal, just like its fixed fields.
The caller proof checks their count against the selected key length.
-/
namespace NativeProof.LocalWireShape
open LocalWire (Kind Row Rows fields field kind)

inductive Channel where
  | shared
  | lookup

-- A blank type list can never match a nonempty framed record.
def infer : Channel → LocalFrame.Row → List Kind
  | .shared, [85] :: _ => [.tag,.num,.num,.tag]                          -- U
  | .shared, [66] :: _ | .shared, [69] :: _ => [.tag,.num,.num,.num,.image] -- B E
  | .shared, [83] :: _ => [.tag,.num,.num]                               -- S
  | .shared, [71] :: _ => [.tag,.num,.num,.num,.num]                     -- G
  | .shared, [76] :: _ => [.tag,.num,.num,.num,.num,.num,.image]         -- L
  | .shared, [84] :: _ => [.tag,.num,.num,.num,.num,.num,.image,.num,.image] -- T
  | .shared, [68] :: _ | .shared, [87] :: _ | .shared, [70] :: _
  | .lookup, [81] :: _ | .lookup, [72] :: _ | .lookup, [66] :: _ | .lookup, [67] :: _ =>
    [.tag,.num,.num,.num,.num,.num,.num]                                 -- D W F / Q H B C
  | .lookup, [75] :: tail => .tag :: tail.map (fun _ => .num)            -- K
  | .lookup, [80] :: _ => [.tag,.num,.num,.num,.num,.num,.num,.num]      -- P
  | .lookup, [69] :: _ => [.tag,.num,.num,.num,.num,.num,.num,.num,.num,.num] -- E
  | _, _ => []

def Fits (c : Channel) (r : Row) := infer c (r.map field) = r.map kind
def Shaped (c : Channel) (rs : Rows) := ∀ r ∈ rs, Fits c r

def read (c : Channel) (bs : List Nat) : Option Rows :=
  (LocalFrame.read bs).bind fun lines =>
    LocalWireReader.both (LocalWireReader.both LocalWire.parse) (lines.map (infer c)) lines

theorem derived {c : Channel} {rs : Rows} (ok : Shaped c rs) :
    (fields rs).map (infer c) = LocalWireReader.schema rs := by
  rw [fields, List.map_map, LocalWireReader.schema]
  exact List.map_congr_left (fun r hr => ok r hr)

theorem recover {c : Channel} {ns : List Nat} {rs : Rows}
    (matched : LocalWire.Matched ns rs) (shape : Shaped c rs)
    (decoded : LocalWireReader.decode (LocalWireReader.schema rs) (LocalWire.bytes ns) = some rs) :
    read c (LocalWire.bytes ns) = some rs := by
  rw [read, matched.1, Option.bind_some, derived shape]
  rwa [LocalWireReader.decode, matched.1, Option.bind_some] at decoded

theorem controls :
    let e := [69,32,49,32,49,32,49,32,48,48,10]
    let q := [81,32,49,32,49,32,49,32,48,32,48,32,48,10]
    (read .shared e).isSome = true ∧ (read .lookup e).isNone = true ∧
    (read .shared q).isNone = true ∧ (read .lookup q).isSome = true ∧
    (read .shared [88,32,49,32,49,10]).isNone = true := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``derived
  checkNativeProofAxioms ``recover
  checkNativeProofAxioms ``controls

end NativeProof.LocalWireShape
