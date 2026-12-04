import Std

/-! A terminating reader for the canonical JSON subset present in the pinned
kernel. It accepts printable unescaped ASCII strings and unsigned decimal
naturals, and rejects duplicate keys, trailing data and malformed delimiters.
Every constructor is transparent to independent kernel reduction. -/
namespace NativeProof.CoreJson

inductive J where
  | nil | bool (b : Bool) | nat (n : Nat) | str (s : String)
  | arr (items : List J) | obj (fields : List (String × J))

abbrev Tape := List Char

def stringBody : Tape → List Char → Option (String × Tape)
  | [], _ => none
  | c :: rest, acc =>
    if c == '"' then some (String.ofList acc.reverse,rest)
    else if c == '\\' || c.toNat < 32 || c.toNat ≥ 127 then none
    else stringBody rest (c::acc)

private def digit (ch : Char) := '0'.toNat ≤ ch.toNat && ch.toNat ≤ '9'.toNat

private def decimal : Tape → Nat → Nat × Tape
  | [], n => (n,[])
  | c::cs,n => if digit c then decimal cs (10*n+(c.toNat-'0'.toNat)) else (n,c::cs)

private def literal : List Char → Tape → Option Tape
  | [], rest => some rest
  | _, [] => none
  | a::as',b::bs => if a==b then literal as' bs else none

mutual
  def read (fuel : Nat) (cs : Tape) : Option (J × Tape) :=
    match fuel,cs with
    | k+1, c::tail => do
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
    | _,_ => none
  termination_by structural fuel

  def elements (fuel : Nat) (cs : Tape) (acc : List J) : Option (J × Tape) :=
    match fuel with
    | 0 => none
    | k+1 => do
      let (v,delim::tail) ← read k cs | none
      if delim==']' then return (.arr ((v::acc).reverse),tail)
      guard (delim==',')
      elements k tail (v::acc)
  termination_by structural fuel

  def fields (fuel : Nat) (cs : Tape) (acc : List (String × J)) : Option (J × Tape) :=
    match fuel with
    | 0 => none
    | k+1 => do
      let key ← literal ['"'] cs
      let (name,colon::tail) ← stringBody key [] | none
      guard (colon==':' && !acc.any (fun f => f.1 == name))
      let (v,delim::rest) ← read k tail | none
      if delim=='}' then return (.obj (((name,v)::acc).reverse),rest)
      guard (delim==',')
      fields k rest ((name,v)::acc)
  termination_by structural fuel
end

def parseTape (tape : Tape) : Option J := do
  let (j,[]) ← read 32 tape | none
  return j

def parse (s : String) : Option J := parseTape s.toList

def field (j : J) (name : String) : Option J := do
  let .obj props := j | none
  (props.lookup name)

def one (j : J) : Option (String × J) :=
  match j with | .obj [pair] => some pair | _ => none

theorem controls : (parse "{\"a\":0,\"a\":1}").isNone ∧ (parse "[1,]").isNone ∧
    (parse "01").isNone ∧ (parse "true0").isNone ∧ (parse "[null,true,{\"a\":1}]").isSome := by decide +kernel

end NativeProof.CoreJson
