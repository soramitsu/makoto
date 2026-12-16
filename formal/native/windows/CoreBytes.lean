/- An untrusted JSON tree is a witness for the released bytes. Check it by
   serializing all fields, including the specifications and source spans.
   Packing as (length, little-endian natural) keeps large comparisons cheap. -/
import CoreJson
import Lean

namespace Windows.CoreBytes

open NativeProof.CoreJson

-- Keep reduction of the complete decoded program out of the elaborator.
-- Submit Eq.refl directly to the kernel for this closed equality. A change
-- to any executable operand must fail when the programs differ.
open Lean Meta Elab Tactic in
elab "core_refl" : tactic => do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some (_, _, rhs) := target.eq? | throwError "expected a Core equality"
  let proof ← withOptions (Elab.async.set · false) do
    mkAuxLemma [] target (← mkEqRefl rhs)
  goal.assign (mkConst proof)
  replaceMainGoal []

abbrev Bytes := Nat × Nat

private def cat (l r : Bytes) : Bytes := (l.1 + r.1, l.2 + (r.2 <<< (8 * l.1)))

private def byte (n : Nat) : Bytes := (1, n)

private def decimal : Nat → Nat → Option Bytes
  | 0, _ => none
  | k+1, n => do
    let last := byte (48 + n % 10)
    if n < 10 then return last
    return cat (← decimal k (n / 10)) last

-- The ten releases need only printable, unescaped ASCII. In particular a
-- key or value cannot inject a quote, a backslash or a control character.
private def quoted (s : String) : Option Bytes := do
  let chars := s.toList
  guard (chars.all fun c => 32 ≤ c.toNat && c.toNat ≤ 126 && c.toNat != 34 && c.toNat != 92)
  let text := chars.foldr (fun c acc => cat (byte c.toNat) acc) (byte 34)
  return cat (byte 34) text

private def bracket (first last : Nat) (items : List Bytes) : Bytes :=
  let body := items.foldr (fun x acc => cat x (if acc.1 == 0 then acc else cat (byte 44) acc)) (0, 0)
  cat (byte first) (cat body (byte last))

def encode : Nat → J → Option Bytes
  | 0, _ => none
  | k+1, j => do
    match j with
    | .nil => return (4, 0x6c6c756e)
    | .bool true => return (4, 0x65757274)
    | .bool false => return (5, 0x65736c6166)
    | .nat n => decimal 20 n
    | .str s => quoted s
    | .arr xs => return bracket 91 93 (← xs.mapM (encode k))
    | .obj xs =>
      let fields ← xs.mapM fun (key, value) => do
        return cat (← quoted key) (cat (byte 58) (← encode k value))
      return bracket 123 125 fields

-- The literal below is the complete JSON {"a":[1,false,null],"b":"ok"}.
example : encode 3 (.obj [("a", .arr [.nat 1, .bool false, .nil]), ("b", .str "ok")]) =
    some (29, 0x7d226b6f223a2262222c5d6c6c756e2c65736c61662c315b3a2261227b) := by decide +kernel
example : encode 2 (.arr [.arr [.nat 0]]) = none := by decide +kernel
example : encode 2 (.obj [("\"", .nil)]) = none := by decide +kernel
example : encode 2 (.str "\\") = none := by decide +kernel
example : encode 2 (.str "\n") = none := by decide +kernel
example : encode 2 (.nat (10^20)) = none := by decide +kernel

end Windows.CoreBytes
