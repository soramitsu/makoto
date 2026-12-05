import Lake.Load.Lean.Elab
import Lean.Elab.Frontend
import Saniwa.ProducerLimits
import Saniwa.Export

/-! Tool-owned frontend for regenerated modules and the producer wrapper.
Stock wrappers can share immutable imports. Each starts from the original
environment and a fresh command state. No Lake project or configuration is loaded. -/

open Lean Lean.Elab

namespace Saniwa.Frontend

private def moduleConfig (n : String) : Except String (Name × Array Name) := do
  match n with
  | "MakotoPkg.Defs" => return (`MakotoPkg.Defs, #[`Makoto.Prelude, `Makoto.Proof.Termination])
  | "MakotoPkg.Goals" => return (`MakotoPkg.Goals, #[`MakotoPkg.Defs])
  | "Wrapper" => return (`Wrapper, #[`Makoto.Proof.Auto, `MakotoPkg.Defs, `MakotoPkg.Goals])
  | _ => throw "unknown generated module"

private def options (producer : Bool) : Options := Id.run do
  -- A1 renders an exhaustive byte match as 256 nested integer conditionals.
  let depth := maxRecDepth.set {} 4096
  if producer then
    -- A2 §8: the untrusted wrapper is processed with asynchronous elaboration disabled.
    return maxHeartbeats.set (Elab.inServer.set (Elab.async.set depth false) false) 200000
  -- A1 §1: trusted regeneration sets exactly these three options and nothing else.
  -- `Elab.async` and `Elab.inServer` keep their registered default `false`: only
  -- `runFrontend`, which this program does not use, turns `Elab.async` on when unset, and
  -- `Elab.IO.processCommands` collects the messages of every snapshot either way.
  return (depth.setBool `autoImplicit false).setBool `linter.unusedVariables false

private def severityName : MessageSeverity → String
  | .information => "information"
  | .warning => "warning"
  | .error => "error"

private def requireClean (producer : Bool) (msgs : MessageLog) : IO Unit := do
  let entries := msgs.reportedPlusUnreported.toArray
  unless entries.isEmpty do
    -- The ordinary CLI omits silent diagnostics from its text/JSON output.
    let mut seen : Std.HashSet String := {}
    for msg in entries do
      if producer then
        -- Only an unsolved-goals message is allowed to supply goal residue.
        if msg.kind == `Tactic.unsolvedGoals then
          let residue ← msg.data.toString
          unless seen.contains residue do
            seen := seen.insert residue
            IO.eprintln (Json.mkObj [("kind", .str "Tactic.unsolvedGoals"),
                                     ("data", .str residue)]).compress
      else
        -- Trusted regeneration: every message is already a rejection of the package. Each
        -- one is reported with its position in the generated module (relative to the source
        -- name given on the command line), so that the caller can say why. The text is a
        -- diagnostic only; it never enters a digest or a decision.
        IO.eprintln (Json.mkObj [("kind", .str "message"),
                                 ("severity", .str (severityName msg.severity)),
                                 ("line", toJson msg.pos.line),
                                 ("column", toJson msg.pos.column),
                                 ("data", .str (← msg.data.toString))]).compress
    throw <| IO.userError "frontend produced diagnostics"

private def elaborate (kernel libDir baseDir moduleName source : String) : IO Environment := do
  let (n, imports) ← IO.ofExcept <| moduleConfig moduleName
  let producer := n == `Wrapper
  if producer then
    Saniwa.setProducerLimits
  let opts := options producer
  searchPathRef.set [kernel, libDir, baseDir]
  let ctx := Parser.mkInputContext (← IO.FS.readFile source) (if producer then "Wrapper.lean" else source)
  let (header, parserState, messages) ← Parser.parseHeader ctx
  requireClean producer messages
  let expected : Array Import := #[{ module := `Init }, { module := `Init, isMeta := true }] ++
                                 imports.map (fun mod => { module := mod })
  unless !(HeaderSyntax.isModule header) && HeaderSyntax.imports header == expected do
    throw <| IO.userError "unexpected generated module header"
  let imported ← Lake.importModulesUsingCache (HeaderSyntax.imports header) opts 0
  let env := imported.setMainModule n
  let st ← Elab.IO.processCommands ctx parserState (Elab.Command.mkState env {} opts)
  requireClean producer st.commandState.messages
  return st.commandState.env

private def compile (kernel libDir baseDir moduleName source output : String) : IO Unit := do
  let env ← elaborate kernel libDir baseDir moduleName source
  -- writeModule synchronizes the checked kernel environment and serializes its
  -- module-local declarations under the exact import header used above.
  Lean.writeModule env output (writeIR := true)

/-- Each job uses the stock wrapper and its own message log. The fixed scripts
    in this path have no user metaprogramming. Export only a synchronously
    checked theorem, with the same base and exporter as single production. -/
private def stock (kernel libDir baseDir baseId : String) (jobs : List String) : IO Unit := do
  searchPathRef.set [kernel, libDir, baseDir]
  let base ← importModules #[{ module := `MakotoPkg.Goals }] {} (trustLevel := 0)
                (plugins := #[]) (loadExts := false) (level := .private)
  let mut args := jobs
  let mut i := 0
  while !args.isEmpty do
    let ordinal :: id :: digest :: rest := args | throw <| IO.userError "invalid stock job"
    let path := toString i
    let log ← IO.FS.Handle.mk (path ++ ".log") .write
    IO.withStderr (IO.FS.Stream.ofHandle log) do
      try
        let env ← elaborate kernel libDir baseDir "Wrapper" (path ++ ".lean")
        Saniwa.Export.writeEvidence base env (path ++ ".json") baseId id digest ordinal
        IO.FS.writeFile (path ++ ".ok") ""
      catch e => IO.eprintln e
    log.flush
    args := rest
    i := i + 1

end Saniwa.Frontend

def main (args : List String) : IO UInt32 := do
  if let "stock" :: kernel :: libDir :: baseDir :: baseId :: jobs := args then
    try
      Saniwa.Frontend.stock kernel libDir baseDir baseId jobs
      return 0
    catch _ => return 1
  let [kernel, libDir, baseDir, moduleName, source, output] := args
    | IO.eprintln "invalid frontend arguments"; return 1
  try
    Saniwa.Frontend.compile kernel libDir baseDir moduleName source output
    return 0
  catch _ =>
    IO.eprintln "frontend did not complete with an empty message log"
    return 1
