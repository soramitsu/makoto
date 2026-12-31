import HostTypedExecutable

/-! Run the independent checker with no Ofuda or goal inputs.
    Check the boundary for residual service slices on the same Core. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Shutdown.Joint.Passage.Frontier.ListenerSteps
open Balance.WindowsPair Coverage.Transcript.ServiceRows
set_option autoImplicit false
set_option maxRecDepth 65536

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)

def main (args : List String) : IO Unit := do
  let root::names := args | fail "inputs [packages]"
  let suite := ["echo","gate","codec","divrem","fill","ledger","mask","octet","pair","search",
    "transfer","workspace","crypto","files","tls"]
  if (executable [] 2 108 64).isSome then fail "empty input"
  let mut count := 0
  for name in (if names.isEmpty then suite else names) do
    unless suite.contains name do fail "unknown package"
    let bs := (← IO.FS.readBinFile (System.FilePath.mk root / (name ++ ".json"))).data.toList
    let some (p,t,ids,i) := executable bs 2 108 64 | fail name
    let residual := name == "echo"
    unless p.package == name && p.entry == some i &&
        ids == (if residual then [10] else []) do fail "wrong table"
    for size in [0,14,18,19,20,256] do
      unless passes bs size ids == (!residual || 19 ≤ size) do fail "slice"
    if residual then
      if (executable bs 2 108 0).isSome then fail "empty scan"
      unless (executable bs 3 109 65).isSome do fail "second search"
    let n := (Discharged.published t).length
    IO.println s!"{name} entry {i} claims {n} residuals {ids}"
    (← IO.getStdout).flush
    count := count + n
  if names.isEmpty && count != 847 then fail "goal count"
  IO.println s!"Generated {count} claims from Core alone."
