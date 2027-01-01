import HostFuelWindows
import WindowsSourceExecutionChecks

open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Shutdown.Joint.Passage.Frontier.ListenerSteps
open Balance.WindowsPair
open Coverage.Transcript.ServiceRows
set_option autoImplicit false
set_option maxRecDepth 16384

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Windows replay " ++ msg))

private def receipt (receipts name : String) : IO (List UInt8 × List (List UInt8)) := do
  let dir := System.FilePath.mk receipts / name
  let file := (← IO.FS.readBinFile (dir / "ofuda")).data.toList
  let count := ((← dir.readDir).filter fun item => item.fileName.endsWith ".cert").size
  let mut rs := []
  for i in [:count] do
    rs := (← IO.FS.readBinFile (dir / s!"{i}.cert")).data.toList :: rs
  return (file,rs.reverse)

private def checkPair (prelude : List UInt8) (coreRoot x64Root armRoot name : String) : IO (Nat × List UInt8 × List UInt8) := do
  let bs := (← IO.FS.readBinFile (System.FilePath.mk coreRoot / (name ++ ".json"))).data.toList
  let (xf,xs) ← receipt x64Root name
  let (yf,ys) ← receipt armRoot name
  let some (p,t,ids,x,y,fid,_) := WindowsSource.qualify bs xf xs yf ys prelude | bad name
  let some audit := ValidatorBridge.Flow.Joins.Standalone.scan bs 256 64 ids fid
    | bad s!"{name} entry scan"
  unless audit.omitted == (if name == "echo" then [7,10,14] else []) do
    bad s!"{name} omitted body"
  if name == "gate" then
    let a::b::more := xs | bad "short x64 stream"
    let c::rest := ys | bad "short ARM64 stream"
    let attempt := fun file rows other proof =>
      (WindowsSource.qualify bs file rows other proof prelude).isSome
    if attempt yf ys xf xs || attempt xf xs xf xs || attempt xf (b::a::more) yf ys ||
        attempt xf xs yf ((0::c)::rest) || attempt xf xs yf rest then bad "altered pair"
    for (target,file,cs) in [(Single.Target.x64,xf,xs),(.arm64,yf,ys)] do
      let some (q,u,is,i,_,_) := WindowsSource.accepts target bs prelude file cs
        | bad "independent replay"
      unless q.package == name && i == fid && is == ids &&
          (Discharged.published u).length == cs.length do bad "independent coverage"
      if (WindowsSource.accepts target bs [] file cs).isSome then bad "missing prelude"
  let total := (Discharged.published t).length
  unless p.entry == some fid && p.package == name && x.header.package == name && y.header.package == name &&
      total == xs.length && total == ys.length &&
      ids == (if name == "echo" then [10] else []) do bad "changed coverage"
  if name == "echo" then
    let some closure := p.fns[14]? | bad "worker"
    let missing := {p with fns := p.fns.set 14 {closure with body := none}}
    if (Balance.WindowsPair.root missing 64).isSome ||
        (Balance.WindowsPair.root {p with entry := none} 64).isSome ||
        (Balance.WindowsPair.root p 0).isSome then bad "task table"
    if Balance.supports bs p 18 || passes bs 19 [9] || passes bs 19 [10,10] ||
        passes bs 19 [10,9] || passes bs 19 [9,10] then bad "residual or slice"
    let some f := p.fns[30]? | bad "missing send"
    let changed := {p with fns := p.fns.set 30 {f with intrinsic := none}}
    if covers bs changed [10] || covers [] p [10] then bad "send declaration or source bytes"
  IO.println s!"{name} checked {total} paired claims, reference tasks {ids}"
  (← IO.getStdout).flush
  return (total,x.build,y.build)

def main (args : List String) : IO Unit := do
  let coreRoot::x64Root::armRoot::rest := args | bad "inputs x64 arm [--prelude FILE] [packages]"
  let spec := match rest with
    | "--prelude" :: file :: names => (file,names)
    | _ => ("formal/lean/Makoto/Prelude.lean",rest)
  let prelude := (← IO.FS.readBinFile spec.1).data.toList
  let chosenPackages := spec.2
  let all := ["echo","gate","codec","divrem","fill","ledger","mask","octet","pair","search",
    "transfer","workspace","crypto","files","tls"]
  let mut inventory : Nat × Option (List UInt8 × List UInt8) := (0,none)
  for name in (if chosenPackages.isEmpty then all else chosenPackages) do
    unless all.contains name do bad "unknown package"
    let result ← checkPair prelude coreRoot x64Root armRoot name
    if let some prior := inventory.2 then
      unless prior == result.2 do bad "compiler build changed across packages"
    inventory := (inventory.1 + result.1,some result.2)
  let total := inventory.1
  if chosenPackages.isEmpty && total != 847 then bad "total"
  IO.println s!"Checked {total} pairs of Windows witnesses."
