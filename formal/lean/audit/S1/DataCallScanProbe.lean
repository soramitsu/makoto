import DataCallScanControls
import DataCallScanWindows

/-! Exercise the fixed-array call and inventory the direct calls in
    the Windows packages. Generating a row says nothing about whether
    its logical precondition holds. -/
open Makoto.S1 Schema Raw Full Goal Calls Calls.Separation Local.Pre.StoreView
set_option autoImplicit false

private def failed {α : Type} (why : String) : IO α := throw (IO.userError why)

private def swaps : IO Unit := do
  for bad in [false,true] do
    let bytes := FixedSwap.wire bad
    let some p := decodeAt 256 bytes | failed "decode"
    unless (Scan.checkedCore bytes).isSome == !bad do failed "unexpected proof result"
    let some [(i,a),(j,b)] := Scan.goals p | failed "missing or extra question"
    unless i == 1 && j == 1 && a.site == some 0 && b.site == some 0 &&
        a.hyps.length == 1 && b.hyps.length == 1 && accepts places p do failed "site identity"
    for xs in [([1,2,3] : List UInt8),[255,0,0],[0,0,0],[7,7,8]] do
      match Calls.entryAt 256 bytes 1 (FixedSwap.values xs) ⟨2,1⟩ 2 with
      | .success out =>
        unless !bad && out.state.ticks == 2 && out.memory.live.store.locals == FixedSwap.values xs.reverse do
          failed "wrong swap"
      | .rejected .invalid 0 1 => unless bad do failed "unexpected refusal"
      | .rejected .. => failed "wrong refusal"
  let g := Generic.Published.builtin
  for changed in [{g with requires := g.requires.drop 1},{g with requires := g.requires.reverse},
      {g with params := [⟨0,.Ref⟩,⟨1,.Value⟩,⟨2,.Value⟩]}] do
    if Scan.verify (FixedSwap.changed changed) then failed "altered declaration"
  IO.println "Array swap: 4 returns and 4 refusals, two obligations at caller 1 site 0."

def main (files : List String) : IO Unit := do
  swaps
  let mut structural := 0
  let mut complete := 0
  let mut direct := 0
  let mut sites := 0
  let mut unsupported := 0
  let mut sep := 0
  let mut heap := 0
  for file in files do
    let bytes := (← IO.FS.readBinFile file).data.toList
    let some p := Subset.readCore bytes | failed file
    unless Scan.verify p == Scan.automatic p do failed s!"changed obligations in {p.package}"
    if Scan.automatic p then
      structural := structural+1
      IO.println s!"Empty scan: {p.package} ({(p.fns.filter fun f => f.body.isSome).length} bodies)"
    if (Scan.scan p).isSome then complete := complete+1
    for n in Scan.nodes p do
      let .Call _ (.Fn _) _ _ := n.2.kind | continue
      direct := direct+1
      match Scan.one p n with
      | none =>
        IO.println s!"Unsupported {p.package} {n.1} {n.2.site}"
        unsupported := unsupported+1
      | some issued =>
        for a in issued do
          sites := sites+1
          sep := sep+a.rows.length
          heap := heap+a.required.length
  IO.println s!"Windows calls: {structural} automatic, {complete} full scans, {direct} direct calls, {sites} sites, {unsupported} unsupported."
  IO.println s!"Generated {sep} separation and {heap} heap preconditions."
