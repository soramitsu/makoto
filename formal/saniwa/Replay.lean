import Saniwa.Base

/-! Internal executable of `saniwa check`. Its caller has already bounded,
    canonically decoded and structurally checked the A2 object; the worker receives
    verifier-owned copies. Every replay starts from the original imported base. -/

open Lean Saniwa

private def number (s : String) : Option Nat := do
  let n ← s.toNat?
  guard (s == toString n)
  return n

private partial def readEvidence (stream : IO.FS.Stream) : IO (Except String String) := do
  let mut bytes := ByteArray.empty
  repeat
    let chunk ← stream.read 65536
    if bytes.size + chunk.size > 134217728 then return .error "evidence byte limit exceeded"
    if chunk.isEmpty then break
    bytes := bytes ++ chunk
  let some s := String.fromUTF8? bytes | return .error "invalid evidence UTF-8"
  return .ok s

private def checkOne (env : Environment) (input : IO.FS.Stream) (goal base id digest : String) :
    IO Verdict := do
  let some n := number goal | return .rejected "invalid goal number"
  if n == 0 then return .rejected "invalid goal number"
  let .ok text ← readEvidence input | return .rejected "invalid evidence bytes"
  let .ok j := Json.parse text | return .rejected "invalid evidence JSON"
  match decode j base id digest with
  | .error why => return .rejected why
  | .ok p => replay env n p

/-- Reuse the imported base. Each replay creates its own kernel declarations,
    interrupt counters and axiom audit. No evidence enters the shared base. -/
private def batch (kernel support generated base : String) (jobs : List String) : IO Unit := do
  let env ← importBase kernel support generated
  IO.ofExcept (checkImports env)
  let mut args := jobs
  let mut i := 0
  while !args.isEmpty do
    let goal :: id :: digest :: rest := args | throw <| IO.userError "invalid replay job"
    let file ← IO.FS.Handle.mk (toString i) .read
    let verdict ← checkOne env (IO.FS.Stream.ofHandle file) goal base id digest
    IO.println verdict.json.compress
    args := rest
    i := i + 1

private def dispatch (args : List String) : IO Verdict := do
  match args with
  | ["audit-base", kernel, support, generated, count, expected] =>
    let some n := number count | return .rejected "invalid generated goal count"
    let env ← importBase kernel support generated
    if let .error why := checkImports env then return .rejected why
    let .ok manifest := Json.parse (← IO.FS.readFile expected) | return .rejected "invalid definitions manifest"
    auditBase env n manifest
  | [kernel, support, generated, goal, base, id, digest] =>
    let env ← importBase kernel support generated
    if let .error why := checkImports env then return .rejected why
    checkOne env (← IO.getStdin) goal base id digest
  | _ => return .rejected "invalid replay worker arguments"

def main (args : List String) : IO Unit := do
  if let "batch" :: kernel :: support :: generated :: base :: jobs := args then
    return ← batch kernel support generated base jobs
  let v ← try dispatch args catch _ => pure (Verdict.inconclusive "replay environment unavailable")
  IO.println v.json.compress
