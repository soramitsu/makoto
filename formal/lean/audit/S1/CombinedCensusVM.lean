import CombinedGeneral

/- Executable controls over the exact bytes from each release. -/
open Makoto.S1
open Makoto.S1.CoreVC.Native
open Makoto.S1.CoreVC.Native.OpenLoans
open NativeProof EvidenceReplay

private def octets (path : System.FilePath) : IO (List UInt8) := do
  return (← IO.FS.readBinFile path).data.toList

def main (args : List String) : IO Unit := do
  let dir :: src :: names := args | throw (IO.userError "expected release, prelude and evidence names")
  let root := System.FilePath.mk dir
  let prelude ← octets (System.FilePath.mk src)
  let core ← octets (root / "core.json")
  let manifest ← octets (root / "arith.ofuda")
  let fs ← names.mapM fun (name : String) => do
    return (name,← octets (root / "arith.evidence" / name))
  let pkg : Published.Package := ⟨core,manifest,fs⟩

  let some tree := Verify.parse 256 core | throw (IO.userError "Core parse")
  let some p := Schema.decode tree | throw (IO.userError "Core decode")
  let scalar := Combined.General.scalar p
  let generated := if scalar then
    OpenCore.General.regenerate p (OpenCore.General.ranks p 64) 64
  else (Linear.Combined.interpret p).bind fun ds => Mutable.generate (ds.map Linear.erase)
  let pass := Combined.General.check 64 Example.kernel prelude pkg
  let reverse := Combined.General.check 64 Example.kernel prelude {pkg with files := fs.reverse}
  unless pass == reverse do throw (IO.userError "permutation changed verdict")
  IO.println s!"{scalar} {generated.isSome} {pass} {names.length}"
