import Lean
import Saniwa.Screen

/-! Stock, untrusted term exporter. The sandboxed pinned frontend elaborates each
fixed A1 wrapper synchronously. Its log must be empty before export. Only canonical term data crosses into
replay. -/

open Lean

namespace Saniwa.Export

private def tag (s : String) (args : Array Json := #[]) : Json :=
  .arr (#[.str s] ++ args)

private structure Context where
  base : Kernel.Environment
  producer : Kernel.Environment

private structure Tables where
  names : Array Json := #[tag "a"]
  nameIndex : Std.HashMap Name Nat := { (.anonymous, 0) }
  levels : Array Json := #[]
  levelIndex : Std.HashMap Level Nat := {}
  exprs : Array Json := #[]
  exprIndex : Std.HashMap Json Nat := {}
  -- Fast path over the source DAG; normalized records are interned separately.
  exprCache : ExprStructMap Nat := {}
  decls : Array Json := #[]
  declIndex : Std.HashMap Name Nat := {}
  pending : NameHashSet := {}
  roots : Array Name := #[]
  deriving Inhabited

private abbrev Encode := ReaderT Context (StateT Tables (Except String))

private def name (n : Name) : Encode Nat := do
  if let some i := (← get).nameIndex[n]? then return i
  let record ← match n with
    | .anonymous => throw "missing anonymous name"
    | .str p s => do
      if s.utf8ByteSize > 1024 then throw "name component exceeds limit"
      pure <| tag "s" #[toJson (← name p), .str s]
    | .num p k => do
      if k > 4294967295 then throw "numeric name component exceeds limit"
      pure <| tag "n" #[toJson (← name p), toJson k]
  let i := (← get).names.size
  if i >= 262144 then throw "name table exceeds limit"
  modify fun st => { st with names := st.names.push record, nameIndex := st.nameIndex.insert n i }
  return i

private def level (u : Level) : Encode Nat := do
  if let some i := (← get).levelIndex[u]? then return i
  let record ← match u with
    | .zero => pure <| tag "z"
    | .succ a => pure <| tag "s" #[toJson (← level a)]
    | .max a b => pure <| tag "m" #[toJson (← level a), toJson (← level b)]
    | .imax a b => pure <| tag "i" #[toJson (← level a), toJson (← level b)]
    | .param n => pure <| tag "p" #[toJson (← name n)]
    | .mvar _ => throw "unresolved universe metavariable"
  let i := (← get).levels.size
  if i >= 262144 then throw "universe table exceeds limit"
  modify fun st => { st with levels := st.levels.push record, levelIndex := st.levelIndex.insert u i }
  return i

private def hint : ReducibilityHints → Json
  | .abbrev => tag "a"
  | .opaque => tag "o"
  | .regular h => tag "r" #[toJson h.toNat]

private def root (n : Name) : Encode Unit :=
  modify fun st => { st with roots := st.roots.push n }

mutual
  private partial def expr (e : Expr) : Encode Nat := do
    if let some i := (← get).exprCache[ExprStructEq.mk e]? then return i
    let record ← match e with
      | .mdata _ x => return ← expr x
      | .mvar _ => throw "unresolved expression metavariable"
      | .fvar _ => throw "free variable in exported term"
      | .bvar i => pure <| tag "b" #[toJson i]
      | .sort u => pure <| tag "u" #[toJson (← level u)]
      | .const n us => do
        if us.length > 32 then throw "too many universe arguments"
        let (kind, index) ← if (← read).base.find? n |>.isSome then do
          root n
          pure ("c", ← name n)
        else
          pure ("x", ← auxiliary n)
        pure <| tag kind #[toJson index, toJson (← us.mapM level)]
      | .app f a => pure <| tag "a" #[toJson (← expr f), toJson (← expr a)]
      | .lam n t b _ => pure <| tag "l" #[toJson (← name n), toJson (← expr t), toJson (← expr b)]
      | .forallE n t b _ => pure <| tag "p" #[toJson (← name n), toJson (← expr t), toJson (← expr b)]
      | .letE n t v b _ =>
        pure <| tag "z" #[toJson (← name n), toJson (← expr t), toJson (← expr v), toJson (← expr b)]
      | .lit (.natVal n) => do
        let digits := toString n
        if digits.utf8ByteSize > 4096 then throw "natural literal exceeds limit"
        pure <| tag "n" #[.str digits]
      | .lit (.strVal s) => do
        if s.utf8ByteSize > 65536 then throw "string literal exceeds limit"
        pure <| tag "t" #[.str s]
      | .proj n k x => do
        unless ((← read).base.find? n).isSome do
          throw "projection from a new structure is not supported in 0.1"
        root n
        pure <| tag "j" #[toJson (← name n), toJson k, toJson (← expr x)]
    let i ← match (← get).exprIndex[record]? with
      | some i => pure i
      | none => do
        let i := (← get).exprs.size
        if i >= 2097152 then throw "expression table exceeds limit"
        modify fun st => { st with exprs := st.exprs.push record, exprIndex := st.exprIndex.insert record i }
        pure i
    modify fun st => { st with exprCache := st.exprCache.insert e i }
    return i

  private partial def auxiliary (n : Name) : Encode Nat := do
    if let some i := (← get).declIndex[n]? then return i
    if (← get).pending.contains n then throw "cycle in producer declarations"
    let some ci := (← read).producer.find? n | throw "missing producer declaration"
    let (val, h?) ← match ci with
      | .thmInfo t =>
        if t.all != [n] then throw "mutual theorem block is not supported in 0.1"
        else pure (t.value, none)
      | .defnInfo d =>
        if d.safety != .safe || d.all != [n] then
          throw "non-safe or mutual definition is not supported in 0.1"
        else pure (d.value, some (hint d.hints))
      | _ => throw "new declaration kind is not supported in 0.1"
    if ci.levelParams.length > 32 then throw "too many universe parameters"
    modify fun st => { st with pending := st.pending.insert n }
    let lp ← ci.levelParams.mapM name
    let ty ← expr ci.type
    let v ← expr val
    let fields := [("lp", toJson lp), ("ty", toJson ty), ("val", toJson v)]
    let record := Json.mkObj (match h? with
      | some h => ("hint", h) :: ("k", .str "def") :: fields
      | none => ("k", .str "thm") :: fields)
    let i := (← get).decls.size
    if i >= 16384 then throw "declaration table exceeds limit"
    modify fun st => { st with
      decls := st.decls.push record
      declIndex := st.declIndex.insert n i
      pending := st.pending.erase n }
    return i
end

-- Lean's standard JSON printer escapes some control characters differently.
private def quoted (acc s : String) : String :=
  let chars := "0123456789abcdef".toList.toArray
  (s.foldl (init := acc.push '"') fun a c =>
    match c with
    | '"' => a ++ "\\\""
    | '\\' => a ++ "\\\\"
    | '\x08' => a ++ "\\b"
    | '\t' => a ++ "\\t"
    | '\n' => a ++ "\\n"
    | '\x0c' => a ++ "\\f"
    | '\r' => a ++ "\\r"
    | _ =>
      if c.toNat < 32 then
        (a ++ "\\u00").push chars[c.toNat / 16]! |>.push chars[c.toNat % 16]!
      else a.push c).push '"'

-- Only the shallow wire records are nested here; kernel expression depth is
-- represented by table indices. Object maps iterate in scalar-value key order.
private partial def canonical (acc : String) : Json → String
  | .null => acc ++ "null"
  | .bool b => acc ++ toString b
  | .num n => acc ++ toString n
  | .str s => quoted acc s
  | .arr xs => Id.run do
    let mut out := acc.push '['
    for h : i in [:xs.size] do
      if i > 0 then out := out.push ','
      out := canonical out xs[i]
    return out.push ']'
  | .obj xs => Id.run do
    let mut out := acc.push '{'
    let mut first := true
    for (k, v) in xs do
      if !first then out := out.push ','
      first := false
      out := canonical ((quoted out k).push ':') v
    return out.push '}'

def writeEvidence (base producer : Environment) (output baseId goalId goalDigest ordinal : String) : IO Unit := do
  let some k := ordinal.toNat? | throw <| IO.userError "invalid goal number"
  unless k > 0 && toString k == ordinal do throw <| IO.userError "invalid goal number"
  let goal := Name.str `MakotoPkg.Goals ("G" ++ ordinal)
  let some (.thmInfo t) := producer.toKernelEnv.find? `MakotoEvidence.ev
    | throw <| IO.userError "elaboration did not produce the evidence theorem"
  unless t.levelParams.isEmpty && t.type == mkConst goal do
    throw <| IO.userError "evidence theorem has unexpected statement"
  let (i, st) ← IO.ofExcept <| ((expr t.value).run ⟨base.toKernelEnv, producer.toKernelEnv⟩).run {}
  IO.ofExcept <| Saniwa.screen base (st.roots.push goal)
  let json := Json.mkObj [
    ("evidence", toJson 1), ("profile", .str "saniwa/0.1"), ("base", .str baseId),
    ("goal", Json.mkObj [("id", .str goalId), ("digest", .str goalDigest)]),
    ("decls", .arr st.decls), ("names", .arr st.names), ("levels", .arr st.levels),
    ("exprs", .arr st.exprs), ("proof", toJson i)]
  let bytes := canonical "" json
  if bytes.utf8ByteSize > 134217728 then throw <| IO.userError "evidence exceeds byte limit"
  IO.FS.writeFile output bytes

end Saniwa.Export
