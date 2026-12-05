import Lean.Data.Json
import Lean.Declaration

/-! Internal handoff from the bounded canonical A2 decoder in the Rust entry
point. Turn the indexed wire terms into Lean objects without elaboration,
name resolution, evaluation, or string-based reconstruction of evidence names. -/

namespace Saniwa
open Lean

private abbrev Decode := Except String

private def entry (a : Array α) (i : Json) : Decode α := do
  let some v := a[← i.getNat?]? | throw "invalid table reference"
  return v

private def members (j : Json) (keys : List String) : Decode Unit := do
  let o ← j.getObj?
  unless o.size == keys.length && keys.all o.contains do throw "invalid object members"

private def table (j : Json) (key : String) (limit : Nat) : Decode (Array Json) := do
  let a ← (← j.getObjVal? key).getArr?
  if a.size > limit then throw "table size exceeds the replay profile"
  return a

private def uint32 (j : Json) : Decode Nat := do
  let n ← j.getNat?
  if n >= 2^32 then throw "integer exceeds uint32"
  return n

private def shortList (a : Array α) (j : Json) : Decode (List α) := do
  let indices ← j.getArr?
  if indices.size > 32 then throw "too many universes"
  return (← indices.mapM (entry a)).toList

private def decodeNames (rows : Array Json) : Decode (Array Name) := do
  let mut out := #[]
  for row in rows do
    let n ← match (← row.getArr?) with
    | #[.str "a"] => pure Name.anonymous
    | #[.str "s", p, .str s] => do
      if s.utf8ByteSize > 1024 then throw "oversized name component"
      pure (.str (← entry out p) s)
    | #[.str "n", p, k] => do pure (.num (← entry out p) (← uint32 k))
    | _ => throw "invalid name record"
    unless n.isAnonymous == out.isEmpty do throw "invalid anonymous name"
    out := out.push n
  if out.isEmpty then throw "missing anonymous name"
  return out

private def decodeLevels (rows : Array Json) (names : Array Name) : Decode (Array Level) := do
  let mut out := #[]
  for row in rows do
    let u ← match (← row.getArr?) with
    | #[.str "z"] => pure Level.zero
    | #[.str "s", a] => do pure (.succ (← entry out a))
    | #[.str "m", a, b] => do pure (.max (← entry out a) (← entry out b))
    | #[.str "i", a, b] => do pure (.imax (← entry out a) (← entry out b))
    | #[.str "p", n] => do pure (.param (← entry names n))
    | _ => throw "invalid universe level record"
    out := out.push u
  return out

def auxName (i : Nat) := Name.num `_saniwa.aux i

private def decodeExpr (row : Json) (ns : Array Name) (us : Array Level)
    (es : Array Expr) (declCount : Nat) : Decode Expr := do
  match (← row.getArr?) with
  | #[.str "b", n] =>
    let idx ← n.getNat?
    if idx >= 4096 then throw "loose bound variable"
    return .bvar idx
  | #[.str "u", u] => return .sort (← entry us u)
  | #[.str "c", n, ls] => return .const (← entry ns n) (← shortList us ls)
  | #[.str "x", d, ls] =>
    let i ← d.getNat?
    if i >= declCount then throw "invalid auxiliary reference"
    return .const (auxName i) (← shortList us ls)
  | #[.str "a", f, a] => return .app (← entry es f) (← entry es a)
  | #[.str "l", n, t, b] => return .lam (← entry ns n) (← entry es t) (← entry es b) .default
  | #[.str "p", n, t, b] => return .forallE (← entry ns n) (← entry es t) (← entry es b) .default
  | #[.str "z", n, t, v, b] =>
    return .letE (← entry ns n) (← entry es t) (← entry es v) (← entry es b) false
  | #[.str "n", .str s] =>
    if s.utf8ByteSize > 4096 || (s.length > 1 && s.startsWith "0") then throw "invalid natural literal"
    let some n := s.toNat? | throw "invalid natural literal"
    return .lit (.natVal n)
  | #[.str "t", .str s] =>
    if s.utf8ByteSize > 65536 then throw "oversized string literal"
    return .lit (.strVal s)
  | #[.str "j", n, k, e] => return .proj (← entry ns n) (← k.getNat?) (← entry es e)
  | _ => throw "invalid expression record"

private def hint (j : Json) : Decode ReducibilityHints := do
  match (← j.getArr?) with
  | #[.str "a"] => return .abbrev
  | #[.str "o"] => return .opaque
  | #[.str "r", h] => return .regular (← uint32 h).toUInt32
  | _ => throw "invalid reducibility hint"

private def decodeDecl (j : Json) (i : Nat) (ns : Array Name) (es : Array Expr) : Decode Declaration := do
  let kind ← (← j.getObjVal? "k").getStr?
  let name := auxName i
  let lp ← shortList ns (← j.getObjVal? "lp")
  unless lp.Nodup do throw "repeated universe parameter"
  let type ← entry es (← j.getObjVal? "ty")
  let value ← entry es (← j.getObjVal? "val")
  if type.hasLooseBVars || value.hasLooseBVars then throw "open auxiliary declaration"
  match kind with
  | "def" =>
    members j ["k", "lp", "ty", "val", "hint"]
    let hints ← hint (← j.getObjVal? "hint")
    return .defnDecl { name, levelParams := lp, type, value, hints, safety := .safe, all := [name] }
  | "thm" =>
    members j ["k", "lp", "ty", "val"]
    return .thmDecl { name, levelParams := lp, type, value, all := [name] }
  | _ => throw "unsupported auxiliary declaration"

structure Payload where
  refs : Array Name
  projections : Array (Name × Nat) := #[]
  decls : Array Declaration
  proof : Expr

def decode (j : Json) (base id digest : String) : Decode Payload := do
  members j ["evidence", "profile", "base", "goal", "names", "levels", "exprs", "decls", "proof"]
  let goal ← j.getObjVal? "goal"
  members goal ["id", "digest"]
  unless (← j.getObjVal? "evidence") == toJson 1 &&
      (← j.getObjVal? "profile") == .str "saniwa/0.1" &&
      (← j.getObjVal? "base") == .str base &&
      (← goal.getObjVal? "id") == .str id &&
      (← goal.getObjVal? "digest") == .str digest do throw "evidence envelope mismatch"
  let ns ← decodeNames (← table j "names" 262144)
  let us ← decodeLevels (← table j "levels" 262144) ns
  let declarations ← table j "decls" 16384
  let mut exprs := #[]
  let mut refs := #[]
  let mut projections := #[]
  for row in ← table j "exprs" 2097152 do
    let e ← decodeExpr row ns us exprs declarations.size
    -- Use the wire tag to distinguish external references from auxiliary references.
    match (← row.getArrVal? 0), e with
    | .str "c", .const n _ => refs := refs.push n
    | .str "j", .proj n _ _ =>
      refs := refs.push n
      projections := projections.push (n, ← (← row.getArrVal? 2).getNat?)
    | _, _ => pure ()
    exprs := exprs.push e
  let mut decls := #[]
  for d in declarations do decls := decls.push (← decodeDecl d decls.size ns exprs)
  let proof ← entry exprs (← j.getObjVal? "proof")
  if proof.hasLooseBVars || proof.hasLevelParam then throw "open proof term"
  return { refs, projections, decls, proof }

end Saniwa
