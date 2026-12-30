import HostProjectedAllPostsPackage

open Makoto.S1 Schema Raw Full HostReserve.Projected
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
set_option autoImplicit false
set_option maxRecDepth 8192

private def failed {α : Type} (why : String) : IO α := throw (IO.userError why)

private def obs : HostBox.Obs := fun _ _ => []

/- Change a single claimed result without changing its type or its body.
   The coverage check remains positive. The source proof must now fail. -/
private def falseResult (bs : List UInt8) : IO Unit := do
  let some text := String.fromUTF8? bs.toByteArray | failed "octet encoding"
  let span := "},\"span\":{\"file\":1,\"hi\":189,\"lo\":188}"
  let zero := "\"Int\":\"0\"" ++ span
  let one := "\"Int\":\"1\"" ++ span
  let changed := (text.replace zero one).toUTF8.data.toList
  if changed == bs then failed "missing edit"
  let some q := Raw.decodeAll changed | failed "edited octet did not decode"
  unless AllPosts.scan q [] do failed "edited octet no longer covered"
  let req : HostBox.Request obs :=
    ⟨5,[number 255 .Usize],⟨1024,64⟩,1024,fun _ => true,17,
      fun _ a => Host.fallback obs a.call a.initial,Effects.World.finite [],Calls.noInput⟩
  let .success ans := HostReserve.enter q req | failed "octet execution"
  unless ans.value == number 0 .U8 do failed "octet result"
  if (AllPosts.verify changed).isSome then failed "accepted false octet claim"

def main (args : List String) : IO Unit := do
  let [dir] := args | failed "inputs directory"
  let mut pending := 0
  let mut invalid := 0
  for name in ["codec","crypto","divrem","files","fill","gate","ledger","mask",
      "octet","pair","search","tls","transfer","workspace","echo"] do
    let bs := (← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".json")).data.toList
    let some p := Raw.decodeAll bs | failed s!"{name} read"
    let ids := if name == "echo" then [10] else []
    unless AllPosts.scan p ids do failed s!"{name} coverage"
    for (f,i) in p.fns.zipIdx do
      if f.body.isSome && !f.ensures.isEmpty then
        if AllPosts.scan p (i::ids) then failed s!"{name} {i} pending"
        pending := pending + 1
        for (c,j) in f.ensures.zipIdx do
          let edit := {c with prop := {c.prop with kind := .Local (f.locals.length+1)}}
          let bad := {f with ensures := f.ensures.set j edit}
          let q := {p with fns := p.fns.set i bad}
          if AllPosts.scan q ids then failed s!"{name} {i} {j} invalid local"
          invalid := invalid + 1
    if name == "octet" then falseResult bs
  unless pending == 30 && invalid == 72 do failed "coverage"
  IO.println s!"Rejected {pending} pending body edits and {invalid} invalid postcondition reads."
  IO.println "The changed Octet result passed coverage and returned zero. Its false claim of one was rejected."
