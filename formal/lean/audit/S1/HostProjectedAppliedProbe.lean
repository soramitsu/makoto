import HostProjectedAppliedPackage

/-! Exercise real encoder and decoder equations, both versions of
    the sum argument, the guarded recursive visit and word results.
    A zero-row declaration still needs an authentic body and observer. -/
open Makoto.S1 Schema Raw Full HostReserve.Projected
set_option autoImplicit false
set_option maxRecDepth 65536

private def bad {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def check (dir : System.FilePath) (name : String) (route : WindowsContracts.Route)
    (i count clauses : Nat) (edit : Option (String × String) := none) :
    IO Schema.Program := do
  let core := (← IO.FS.readBinFile (dir / (name ++ ".json"))).data.toList
  let observer ← IO.FS.readBinFile (dir / (name ++ ".ukehi"))
  let some (p,f,gs) := Applied.verify core observer.data.toList route i | bad s!"{name} {i}"
  unless gs.length == count && f.ensures.length == clauses && (Ensure.questions p i f).isNone &&
      gs.all (fun g => g.closed p && decide (g.cls = .specWf) && g.site.isNone) do
    bad s!"declarations {name} {i}"
  if let some (before,after) := edit then
    let some text := String.fromUTF8? observer | bad "observer text"
    let changed := text.replace before after
    if changed == text || (Applied.verify core changed.toUTF8.data.toList route i).isSome then
      bad s!"{name} edit {before}"
  return p

private def refuse (p : Schema.Program) (i j : Nat) (edited : SpecFn) : IO Unit := do
  let some f := p.fns[i]? | bad "caller"
  if (Applied.emit {p with specFns := p.specFns.set j edited} f).isSome then
    bad s!"accepted declaration {edited.name.name}"

private def obs : HostBox.Obs := fun _ _ => []

private def run (p : Schema.Program) (fid : Nat) (args : List Full.Value)
    (value : Full.Value) (slots : List Full.Value) : IO Unit := do
  let req : HostBox.Request obs :=
    ⟨fid,args,⟨1024,64⟩,1024,fun _ => true,17,(fun _ a => Host.fallback obs a.call a.initial),
      Effects.World.finite [],Calls.noInput⟩
  let .rejected .limit _ _ := HostReserve.enter p {req with fuel := 0} | bad "short fuel"
  let .success out := HostReserve.enter p req | bad s!"run {p.package} {fid}"
  let after := out.memory.host.calls.live.store.locals.take slots.length
  unless out.value == value && after == slots do bad s!"{p.package} {fid} returned slots"

private def list (t : IntTy) (xs : List Int) := Full.Value.node .array (xs.map (number · t))

def main (args : List String) : IO Unit := do
  let [root] := args | bad "input directory"
  let codec ← check root "codec" (.defined .codec) 8 4 2
    (some ("(lt i1 (Makoto.Seq.len ((fn codec.encode_spec) v0)))",
           "(lt i2 (Makoto.Seq.len ((fn codec.encode_spec) v0)))"))
  let some enc := codec.specFns[0]? | bad "encoder"
  let .SeqPush first last := enc.body.kind | bad "sequence"
  let .Binary .Div x k := last.kind | bad "division"
  let zero := {last with kind := .Binary .Div x {k with kind := .Int "0"}}
  refuse codec 8 0 {enc with body := {enc.body with kind := .SeqPush first zero}}
  let number16 := number 48879 .U16
  let bytes := list .U8 [239,190]
  run codec 8 [number16] bytes []
  let decoder ← check root "codec" (.defined .codec) 9 2 1
  let some dec := decoder.specFns[1]? | bad "decoder"
  for badIds in [[0,0],[1],[1,2]] do refuse decoder 9 1 {dec with params := badIds}
  run decoder 9 [bytes] number16 []
  let ledger ← check root "ledger" (.defined .ledger) 8 8 6
    (some ("(lt v1 (Makoto.Seq.len v5))","(lt v2 (Makoto.Seq.len v5))"))
  let before := list .U64 [17,4,8]
  let move := [before,number 0 .Usize,number 1 .Usize]
  run ledger 8 (move ++ [number 5 .U64]) (bit true) [list .U64 [12,9,8]]
  run ledger 8 (move ++ [number 18 .U64]) (bit false) [before]
  let mask ← check root "mask" (.defined .mask) 7 0 1
    (some ("(Makoto.bxor n32 f v0 v1)","(Makoto.bxor n32 f v1 v0)"))
  let some spec := mask.specFns[0]? | bad "mask"
  refuse mask 7 0 {spec with ret := .Int .U8}
  run mask 7 [number 170 .U32,number 255 .U32] (number 85 .U32) []
  let plus ← check root "workspace" (.defined .workspace) 5 0 2
  run plus 5 [number 255 .U8,number 1 .U8] (number 0 .U8) []
  let visits ← check root "workspace" (.defined .workspace) 6 33 11
    (some ("(and (and (le i0 v1) (lt v1 (Makoto.Seq.len v0))) (lt v1 i8))",
           "(and (and (le i0 v1) (lt v1 (Makoto.Seq.len v0))) (lt v1 i9))"))
  let some visitFn := visits.specFns[1]? | bad "total"
  refuse visits 6 1 {visitFn with requires := []}
  run visits 6 [list .U8 [0,0,0,9],number 2 .Usize] (number 6 .U8) [list .U8 [1,2,3,9]]
  IO.println "Matched 47 generated duties and 23 postconditions across six additional Windows bodies."
  IO.println "Checked seven returns and seven fuel limits. Rejected six declaration edits and four observer edits."
