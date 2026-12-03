import Saniwa.Export

open Lean

namespace Saniwa.Export

def run (libDir library baseDir wrapper output baseId goalId goalDigest ordinal : String) : IO Unit := do
  let wrapper : System.FilePath := wrapper
  unless wrapper.fileName == some "Wrapper.olean" do
    throw <| IO.userError "expected compiled Wrapper.olean"
  let some scratch := wrapper.parent | throw <| IO.userError "missing isolated wrapper directory"
  let paths : System.SearchPath := [libDir, library, baseDir]
  searchPathRef.set paths
  let base ← importModules #[{ module := `MakotoPkg.Goals }] {} (trustLevel := 0)
                (plugins := #[]) (loadExts := false) (level := .private)
  searchPathRef.set (paths ++ [scratch])
  let producer ← importModules #[{ module := `Wrapper }] {} (trustLevel := 0)
                    (plugins := #[]) (loadExts := false) (level := .private)
  writeEvidence base producer output baseId goalId goalDigest ordinal

end Saniwa.Export

def main (args : List String) : IO UInt32 := do
  match args with
  | [libDir, library, baseDir, wrapper, output, baseId, goalId, goalDigest, ordinal] =>
    try
      Saniwa.Export.run libDir library baseDir wrapper output baseId goalId goalDigest ordinal
      return 0
    catch e =>
      IO.eprintln e
      return 1
  | _ =>
    IO.eprintln "expected pinned library, Makoto library, base, wrapper, output, envelope, and goal number"
    return 1
