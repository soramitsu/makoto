import HostLockTargets
import DataBytes

/-! Scan all the decoded Windows bodies. Replacing a callback
    target with an absent declaration or an external function
    must fail, including in unsupported branches and loop heads. -/
open Makoto.S1 Schema Cooperative Network
set_option autoImplicit false
set_option maxRecDepth 8192

private def fail {α : Type} (why : String) : IO α := throw (IO.userError why)
private def stmt (k : StmtKind) : Stmt := ⟨k,0,⟨0,0,0⟩⟩
private def inside (i : Nat) :=
  let call := stmt (.WithLock none ⟨0,[]⟩ i [])
  let guard := stmt (.If (.Copy 0) [] [call])
  [[call],[guard],[stmt (.While [guard] (.Copy 0) [] [] [] false)],
    [stmt (.While [] (.Copy 0) [] [] [guard] false)]]

def main (args : List String) : IO Unit := do
  let root :: _ := args | fail "provide Windows Core directory"
  let names := ["echo","gate","codec","divrem","fill","ledger","mask","octet","pair",
    "search","transfer","workspace","crypto","files","tls"]
  for name in names do
    let file := System.FilePath.mk root / (name ++ ".json")
    let some p := Raw.decodeAll (← IO.FS.readBinFile file).data.toList | fail name
    unless Registry.checks p 64 do fail s!"callback scan {name}"
    if name == "echo" then
      for body in inside 14 do
        unless Registry.scan p 64 body do fail "defined function"
      for i in [35,p.fns.length] do
        for body in inside i do
          if Registry.scan p 64 body then fail "undefined callback"
  IO.println "Scanned 15 Windows programs. Accepted 4 callback paths and refused 8 edited paths."
