import DataCallRun
import DataBytes

/- Runtime checks on the canonical echo.json emitted for the Windows release.
   A failed check rejects the entire run, including any malformed inputs. -/
open Makoto.S1 Schema Raw Full

private def failed {α : Type} (s : String) : IO α := throw (IO.userError s)

private def fixtureProgram (bytes : List UInt8) : Option Program := do
  let tree ← jsonAt (bytes.length+1) bytes
  guard (Windows.CoreBytes.encode (bytes.length+1) tree = some (packQuick bytes))
  Schema.decode tree

private theorem fixtureProgramEq (bytes : List UInt8) : fixtureProgram bytes = decodeAll bytes := by
  simp only [fixtureProgram,decodeAll,decodeAt,packQuickEq]

private def result (p : Program) (f : Nat) (args : List Value) : IO Value := do
  match Calls.enter p f args ⟨100000,256⟩ 200000 with
  | .success out => return out.value
  | .rejected e site ticks => failed s!"{f} {reprStr e}, site {site}, ticks {ticks}"

private def index (p : Program) (modName name : String) : IO Nat := do
  let some (_,i) := p.fns.zipIdx.find? (fun (f,_) => f.name.modName == modName && f.name.name == name)
    | failed s!"missing {modName}::{name}"
  return i

private def expected : List (String × Option Nat) :=
  [("123456",none),("",none),("0",none),("00000",none),("00001",some 1),
   ("000001",none),("9",some 9),("09",some 9),("10",some 10),("11",some 11),
   ("99",some 99),("65534",some 65534),("65535",some 65535),("65536",none),
   ("99999",none),("1x",none),("+1",none),(" 7",none),("1/",none),("1:",none)]

private def controls (p : Program) (caller : Nat) : IO Unit := do
  let s : Store := {locals := [Constant.value [99],boxed 11 (number 101 .U8)],retired := [16]}
  if (Calls.pass p false s 0 .Ref (.Const 6)).isSome ||
     (Calls.pass p true s 0 .RefMut (.Const 6)).isSome ||
     (Calls.pass p true s 0 .Value (.Const 6)).isSome ||
     (Calls.pass p true s 0 .Ghost (.Const 6)).isSome ||
     (Calls.pass p true s 0 .Ref (.Const p.consts.length)).isSome then failed "malformed loan accepted"
  let some c := p.consts[6]? | failed "missing constant"
  let bad := {p with consts := p.consts.set 6 {c with ty := .Array (.Int .U8) 5}}
  let .rejected .invalid 0 _ := Calls.enter bad caller [] ⟨100000,256⟩ 200000
    | failed "malformed constant did not reject at the call"
  let slice := fun _ : Nat => true
  let some (vs,looks,[],s') := Calls.lend p slice s 0 [⟨0,.Ref⟩,⟨1,.Ref⟩]
      [.Const 7,.Shared ⟨0,[]⟩] | failed "combined loan failed"
  unless vs == [Constant.value [],Constant.value [99]] &&
      looks == [(0,none),(1,some ⟨0,[]⟩)] && s.locals == s'.locals &&
      s.inventory == s'.inventory && Calls.steady slice s' vs looks do
    failed "wrong value, origin or inventory"
  if Calls.steady slice {s' with locals := [Constant.value [98]]} vs looks then
    failed "a later change to a borrowed caller place was ignored"

def main (files : List String) : IO Unit := do
  let [file] := files | failed "expected echo.json"
  let some p := fixtureProgram (← IO.FS.readBinFile file).data.toList | failed file
  let parser ← index p "echo" "parse_port"
  let caller ← index p "main" "parses_ports"
  let boundary ← index p "echo" "port_boundaries"
  controls p caller
  for (i,want) in [(caller,[6,7]),(boundary,List.range' 7 19)] do
    let some f := p.fns[i]? | failed "missing caller"
    let some body := f.body | failed "missing caller body"
    let mut indices := []
    for stmt in body do
      match stmt.kind with
      | .Call _ (.Fn g) [.Const j] [] =>
        unless g == parser do failed "unexpected callee"
        indices := j :: indices
      | .Call .. => failed "unexpected call form"
      | _ => pure ()
    unless indices.reverse == want do failed "wrong constant order"
    let v ← result p i []
    unless v.kind == .unit do failed "expected unit"
  for ((text,want),i) in expected.zipIdx 6 do
    let some (v,[(0,none)],[],_) := Calls.pass p true {locals := []} 0 .Ref (.Const i)
      | failed s!"constant {i}"
    unless v == Constant.value (text.toUTF8.data.toList.map UInt8.toNat) &&
        v.live && v.owners.isEmpty do failed s!"incorrect constant {i}"
    let output ← result p parser [v]
    match output,want with
    | .node .none [],none => pure ()
    | .node .some [.node (.number n .U16) []],some m => unless n == m do failed s!"expected {m}, saw {n}"
    | _,_ => failed s!"wrong parse result for constant {i}"
  IO.println "echo constant loans OK: both callers, 21 arguments, 20 literal and parse results, mixed origins, 7 controls"
