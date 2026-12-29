import EchoWorkerService
import HostReadyInputs

open Makoto.S1 HostLive HostLive.Samples StaticFlow
set_option autoImplicit false

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected echo.json"
  let bytes := (← IO.FS.readBinFile path).data.toList
  unless Worker.together bytes do failCase "worker program"
  IO.println "One Echo worker for network, receive, callback and close, one completion table."
