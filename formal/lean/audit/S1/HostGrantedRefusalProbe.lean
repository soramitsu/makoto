import HostGrantedRefusalTimeBound

/-! Use one setup and one projected heap policy on all four pairs
    of allocator answers. Check that a running cut, an undersized
    budget or a padded deadline cannot stand for the actual exit. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root grant)
open Entry.Dispatch.Rules.Levels.Coverage.Projected
open Grant.Family
set_option autoImplicit false
set_option maxRecDepth 16384

private def bad {α : Type} (why : String) : IO α := throw (IO.userError why)

def main (args : List String) : IO Unit := do
  let [file] := args | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  for answer in [false,true] do
    let pick := fun (_ : HostReserve.VC.Input) (_ : Nat) => answer
    for minimum in [0,57] do
      let some (p,s,_) := allInputs bs pick minimum 19 | bad "startup"
      let rest := Grant.installed p pick minimum 19
      let q := s.first.before
      let init := Tasks.initial 10 q
      for (a,b) in [(false,false),(false,true),(true,false),(true,true)] do
        let o := Refusal.twoBits a b
        let n := if a then 6 else 3
        let run := Refusal.inspect p root.budget rest o
        if run n init (Grant.fresh 0) != !(a && b) then bad "wrong exit"
        if run (n-1) init (Grant.fresh 0) then bad "short budget"
        if run (n+1) init (Grant.fresh 0) then bad "padded deadline"
        if run n init (ledger 0 []) then bad "premature wrappers"
  IO.println "Four service settings and all four allocation pairs agreed on three turns, six turns or no exit. Rejected short and padded deadlines and premature wrappers."
