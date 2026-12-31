import CoreJson
import Lean

/-! Expose just the one-step equations needed by the fuel proof.
    The lexer used by CoreJson is private. Definitional equalities
    check these equations against the imported reader. -/
namespace Makoto.S1.Raw.Fuel
open NativeProof.CoreJson
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

-- Only the declaration names are resolved here. The equations below
-- use kernel conversion on the original lexer.
open Lean Elab Term in
local elab "jsonLiteral" : term =>
  return mkConst (mkPrivateNameCore `CoreJson `NativeProof.CoreJson.literal)
open Lean Elab Term in
local elab "jsonDecimal" : term =>
  return mkConst (mkPrivateNameCore `CoreJson `NativeProof.CoreJson.decimal)
open Lean Elab Term in
local elab "jsonDigit" : term =>
  return mkConst (mkPrivateNameCore `CoreJson `NativeProof.CoreJson.digit)

def literal : List Char → Tape → Option Tape := jsonLiteral
def decimal : Tape → Nat → Nat × Tape := jsonDecimal
def digit : Char → Bool := jsonDigit

theorem literalCons (a c : Char) (as' cs : Tape) :
    literal (a::as') (c::cs) = if a==c then literal as' cs else none := by rfl

theorem decimalCons (c : Char) (cs : Tape) (n : Nat) :
    decimal (c::cs) n = if digit c then decimal cs (10*n+(c.toNat-'0'.toNat)) else (n,c::cs) := by rfl

def front (k : Nat) (c : Char) (tail : Tape) : Option (J × Tape) := do
  if c=='"' then
    let (s,rest) ← stringBody tail []
    return (.str s,rest)
  if c=='{' then
    if let some rest := literal ['}'] tail then return (.obj [],rest)
    return ← fields k tail []
  if c=='[' then
    if let some rest := literal [']'] tail then return (.arr [],rest)
    return ← elements k tail []
  if c=='n' then return (.nil,← literal ['u','l','l'] tail)
  if c=='t' then return (.bool true,← literal ['r','u','e'] tail)
  if c=='f' then return (.bool false,← literal ['a','l','s','e'] tail)
  if c=='0' then return (.nat 0,tail)
  guard (digit c)
  let (n,rest) := decimal tail (c.toNat-'0'.toNat)
  return (.nat n,rest)

theorem readNext (k : Nat) (c : Char) (tail : Tape) :
    NativeProof.CoreJson.read (k+1) (c::tail) = front k c tail := by
  rw [NativeProof.CoreJson.read]
  rfl

def named (k : Nat) (cs : Tape) (acc : List (String × J)) : Option (J × Tape) := do
  let key ← literal ['"'] cs
  let (name,colon::tail) ← stringBody key [] | none
  guard (colon==':' && !acc.any (fun f => f.1 == name))
  let (v,delim::rest) ← NativeProof.CoreJson.read k tail | none
  if delim=='}' then return (.obj (((name,v)::acc).reverse),rest)
  guard (delim==',')
  fields k rest ((name,v)::acc)

theorem fieldNext (k : Nat) (cs : Tape) (acc : List (String × J)) :
    fields (k+1) cs acc = named k cs acc := by
  rw [fields]
  rfl

#print axioms fieldNext
#print axioms readNext
end Makoto.S1.Raw.Fuel
