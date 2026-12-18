/- Common fields of the two executable fragments. CoreBytes checks the
   complete JSON tree against its released bytes before projection. -/
import CoreJson

namespace Windows.Decode

open NativeProof.CoreJson

def asNat : J → Option Nat | .nat n => some n | _ => none
def asString : J → Option String | .str s => some s | _ => none
def asArray : J → Option (List J) | .arr a => some a | _ => none
def isNull : J → Bool | .nil => true | _ => false
def isTrue : J → Bool | .bool true => true | _ => false
def isFalse : J → Bool | .bool false => true | _ => false

def variant (tag : String) (j : J) : Option J := do
  let (key, payload) ← one j
  guard (key == tag)
  return payload

def intTag (j : J) : Option String := do
  asString (← variant "Int" j)

def intVal (j : J) : Option Int := do
  let text ← asString (← field j "value")
  match text.toList with
  | '-' :: rest =>
    let .nat n ← parseTape rest | none
    guard (0 < n)
    return -Int.ofNat n
  | digits => return Int.ofNat (← asNat (← parseTape digits))

end Windows.Decode
