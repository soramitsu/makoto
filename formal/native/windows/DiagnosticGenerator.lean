import DiagnosticGraph
import DiagnosticPrefix
import WriteGenerator

namespace Windows

def generateDiagnostic (file : Option Image) (cfg : Scenario) (message live : List Nat) : IO Unit := do
  let some p := file | throw (IO.userError "diagnostic PE refused")
  let some s := beforeWrite {p with scenario := cfg} (initial p) 4096
    | throw (IO.userError "no diagnostic write reached")
  enumerateFrames ⟨s, [message]⟩ (diagnosticNext p live) true

end Windows
