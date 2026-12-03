import Lean

namespace Makoto.SourceAudit

/-- Strip comments and white space from the fixed C sources covered by native audits. -/
def cTokens (source : String) : String :=
  -- The audited kernels use block comments and have no comment delimiters in literals.
  let pieces := source.splitOn "/*"
  let body := pieces.head! ++ String.join
    (pieces.tail.map fun s => String.intercalate "*/" ((s.splitOn "*/").drop 1))
  let lines := (body.splitOn "\n").map fun s => (s.splitOn "//").head!
  String.ofList ((String.join lines).toList.filter fun c => !c.isWhitespace)

end Makoto.SourceAudit
