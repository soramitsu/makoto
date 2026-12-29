import DataRankedBytes
import DataRankedOrderedPackage

/-! Find candidate ranks for individual definitions in canonical Core.
    Recheck the complete assignment after scheduling. The theorem
    concerns this final check, independently of the search method. -/

open Makoto.S1 Schema Raw Full Goal Ranked
set_option autoImplicit false
set_option maxRecDepth 8192

private def search (p : Program) : Plan := Id.run do
  let mut keys := #[]
  for (f,i) in p.specFns.zipIdx do
    let key := (f.params ++ [0]).find? fun k =>
      scan p ⟨fun j => if j == i then 1 else 0,fun _ => k⟩ i false f.body
    keys := keys.push key
  let mut levels := Array.replicate p.specFns.length 0
  for n in [:p.specFns.length] do
    let mut changed := false
    for (f,i) in p.specFns.zipIdx do
      if keys[i]?.join.isSome && levels[i]?.getD 0 == 0 &&
          says (fun j => j == i || keys[j]?.join.isNone ||
            (levels[j]?.getD 0 > 0 && levels[j]?.getD 0 ≤ n)) f.body then
        levels := levels.setIfInBounds i (n+1)
        changed := true
    unless changed do break
  return ⟨fun i => levels[i]?.getD 0,fun i => keys[i]?.join.getD 0⟩

private def independent (p : Program) (u : Plan) (start : Array Nat) : Array Nat := Id.run do
  let mut chosen := start
  for n in [:p.specFns.length] do
    for (f,i) in p.specFns.zipIdx do
      if u.level i == n+1 && !chosen.contains i && says (fun j => i == j || chosen.contains j) f.body then
        chosen := chosen.push i
  return chosen

private def callers (p : Program) (group : Nat → Bool) : Array Nat := Id.run do
  let mut moved := #[]
  for _ in [:p.specFns.length] do
    let start := moved.size
    for (f,i) in p.specFns.zipIdx do
      if !group i && !moved.contains i &&
          !says (fun j => !group j && !moved.contains j) f.body then
        moved := moved.push i
    if moved.size == start then break
  return moved

def main (paths : List String) : IO Unit := do
  if paths.isEmpty then throw (IO.userError "expected canonical Core files")
  for path in paths do
    let bytes := (← IO.FS.readBinFile path).data.toList
    let some p := Bytes.read 16 (bytes.length+1) bytes |
      throw (IO.userError s!"invalid or noncanonical Core in {path}")
    let u := search p
    let remaining := fun i => u.level i == 0
    unless Residual.check p remaining u do throw (IO.userError s!"invalid plan in {path}")
    let free := independent p u #[]
    unless Independent.check p (fun i => !free.contains i) u do
      throw (IO.userError s!"dependent subset in {path}")
    let mut known := #[]
    for (f,i) in p.specFns.zipIdx do
      if (Digits.read i f).isSome then known := known.push i
    let found := fun i => (Digits.code p i).isSome
    let pending := fun i => remaining i && !found i
    let closed := independent p u known
    unless Foundation.check p found pending u &&
        Foundation.closed p found (fun i => !closed.contains i) u do
      throw (IO.userError s!"invalid digit interpretation in {path}")
    let unchecked := fun i => pending i && !FiniteChain.known p i
    unless FiniteChain.check p unchecked u do
      throw (IO.userError s!"invalid finite interpretation in {path}")
    let unsolved := fun i => unchecked i && !Absorb.known p i
    unless Absorb.check p unsolved u do
      throw (IO.userError s!"invalid product or conjunction interpretation in {path}")
    let rest := fun i => unsolved i && !Interval.known p i
    unless Interval.check p rest u do
      throw (IO.userError s!"invalid interval interpretation in {path}")
    let left := fun i => rest i && !Padded.known p i
    unless Padded.check p left u do
      throw (IO.userError s!"invalid forward recurrence in {path}")
    let group := fun i => left i && (p.specFns[i]?).any fun f => decide (f.ret = .Bool)
    let later := callers p group
    let openRows := fun i => left i && !group i
    unless Positive.plan p openRows group later.contains u do
      throw (IO.userError s!"invalid Boolean interpretation in {path}")
    let prefixSize := 30
    unless Positive.cut p prefixSize group later.contains u do
      throw (IO.userError s!"invalid dependency prefix in {path}")
    IO.println "Every model of the first 30 declarations extends to this table."
    let writes := fun i => decide (i < prefixSize) && (p.specFns[i]?).any (Countdown.read i)
    let other := fun i => openRows i && !writes i
    unless Sequential.check prefixSize group later.contains p other u do
      throw (IO.userError s!"invalid sequential interpretation in {path}")
    let picks := fun i => decide (i < prefixSize) && (p.specFns[i]?).any (Iteration.check 8 p i)
    let pendingRecords := fun i => other i && !picks i
    unless Sequential.combine (Iteration.accepts 8) prefixSize group later.contains p pendingRecords u do
      throw (IO.userError s!"invalid vector interpretation in {path}")
    let records := fun i => decide (i < prefixSize) && (p.specFns[i]?).any (Records.check 8 p i)
    let openAfter := fun i => pendingRecords i && !records i
    unless Ordered.check 8 prefixSize group later.contains p u do
      throw (IO.userError s!"incomplete equations in {path}")
    IO.println s!"{p.package} complete interpretation checked."
    let mut chosenRecords := #[]
    let mut vectors := #[]
    let mut arrays := #[]
    let mut linear := #[]
    let mut positive := #[]
    let mut intervals := #[]
    let mut absorbed := #[]
    let mut extra := #[]
    let mut unresolved := #[]
    let mut recursive := #[]
    for (f,i) in p.specFns.zipIdx do
      let name := s!"{f.name.modName}::{f.name.name}"
      if FiniteChain.known p i then extra := extra.push name
      else if Absorb.known p i then absorbed := absorbed.push name
      else if Interval.active p i then intervals := intervals.push name
      else if Padded.known p i then linear := linear.push name
      else if group i then positive := positive.push name
      else if writes i then arrays := arrays.push name
      else if picks i then vectors := vectors.push name
      else if records i then chosenRecords := chosenRecords.push name
      else if openAfter i then unresolved := unresolved.push name
      else if f.recursive then recursive := recursive.push name
    let determined := p.specFns.zipIdx.countP fun (_,i) => !pending i
    let ranked := p.specFns.zipIdx.countP fun (_,i) => !remaining i
    IO.println s!"{p.package} ranked {ranked}/{p.specFns.length} with {free.size} independent."
    IO.println s!"{p.package} {determined}/{p.specFns.length} equations solved relative to {p.specFns.length - determined} remaining."
    IO.println s!"Independent of the remaining equations {closed.size}/{p.specFns.length}."
    IO.println s!"Solved recursions {recursive}"
    IO.println s!"Finite recurrences with chosen solutions {extra}"
    IO.println s!"Product and conjunction recurrences with chosen solutions {absorbed}"
    IO.println s!"Interval recurrences with chosen solutions {intervals}"
    IO.println s!"Forward recurrences with chosen solutions {linear}"
    IO.println s!"Positive Boolean recurrences {positive}, {later.size} dependent rows."
    IO.println s!"Array writes {arrays}"
    IO.println s!"Vector recurrences {vectors}"
    IO.println s!"Record recurrences {chosenRecords}"
    IO.println s!"After those choices {p.specFns.length - unresolved.size}/{p.specFns.length} solved, {unresolved.size} remaining."
    IO.println s!"Remaining {unresolved}"
