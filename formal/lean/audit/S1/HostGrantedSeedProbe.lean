import HostGrantedSeedRelease

/-! Check the forced route on the actual Echo handoff. An oracle
    supplying only the first two grants must reach the same frame
    checks. Stop on either denial or a corrupted initial inventory. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Entry.Dispatch.Rules.Levels.Coverage.Projected
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (why : String) : IO α := throw (IO.userError why)

def main (args : List String) : IO Unit := do
  let [file] := args | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let pick := fun (_ : HostReserve.VC.Input) => grant
  let some (p,s,r) := Grant.Family.startup bs pick 57 19 | bad "forced grant setup"
  let q := s.first.before
  let some (.live 10 v) := r.tasks.read 1 | bad "listener"
  unless r.tasks.next == 2 && v.data.next == 2 && (v.aux 14).isNone &&
      Grant.policy.view.stack v == [101,102] do bad "parent frame"
  let start := fun o => Grant.Family.setup (Grant.Family.system p pick 57 19 o) q
  let some alt := start (fun i => decide (i < 2)) | bad "two grants"
  unless Grant.Family.scan alt do bad "altered frame"
  for denied in [0,1] do
    if (start (fun i => i != denied)).isSome then bad "denied allocation"
  let check := Grant.Family.seed p root.budget (Grant.installed p pick 57 19)
  let pool := Mutex.initial q
  if (check 6 (pool.resume 1 14 q) (Grant.fresh 0)).isSome then bad "listener tag"
  if (check 6 pool (Grant.Family.ledger 0 [])).isSome then bad "early aliases"
  if (check 8 pool (Grant.fresh 0)).isSome then bad "ambiguous fork"
  IO.println "Echo forced all six setup steps and retained both wrappers with only two grants. Rejected both denials, wrong tag, premature aliases and a fork as a deterministic step."
