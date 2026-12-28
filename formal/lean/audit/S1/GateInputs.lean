import DataBytes

/- Check the projection used by GateLoop on the released Core. This
   observer is a regression on the decoded instructions, not an
   equivalence theorem for the general interpreter. -/
open Makoto.S1 Schema Raw
set_option autoImplicit false
set_option maxHeartbeats 6000000

private def testByte : List Stmt → Bool
  | [⟨.BoundsCheck 5 (.Const (.Int "0" .Usize)) ⟨0,[]⟩,6,_⟩,
     ⟨.Let 6 (.Load ⟨0,[.Index 5]⟩),7,_⟩,
     ⟨.Call (some 7) (.Fn 8) [.Value (.Copy 6)] [],8,_⟩,
     ⟨.Let 4 (.Use (.Copy 7)),9,_⟩] => true
  | _ => false

private def iteration : List Stmt → Bool
  | [⟨.Call (some 1) (.Fn 9) [.Mut ⟨0,[]⟩,.Value (.Const (.Int "1" .Usize))] [],2,_⟩,
     ⟨.Let 2 (.Use (.Copy 1)),3,_⟩,
     ⟨.Let 3 (.Binary .Eq (.Copy 2) (.Const (.Int "0" .I64))),4,_⟩,
     ⟨.If (.Copy 3) yes [⟨.Let 4 (.Use (.Const (.Bool false))),10,_⟩],5,_⟩,
     ⟨.If (.Copy 4) [⟨.Break 0,12,_⟩] [],11,_⟩] => testByte yes
  | _ => false

private def draw : List Stmt → Bool
  | [⟨.Let 0 (.Repeat (.Const (.Int "0" .U8)) 1),0,_⟩,
     ⟨.While [] (.Const (.Bool true)) [] [] body false,1,_⟩,
     ⟨.BoundsCheck 8 (.Const (.Int "0" .Usize)) ⟨0,[]⟩,13,_⟩,
     ⟨.Let 9 (.Load ⟨0,[.Index 8]⟩),14,_⟩,
     ⟨.Return (some (.Copy 9)),15,_⟩] => iteration body
  | _ => false

private def matchesGate (p : Program) : Bool := Id.run do
  let some f := p.fns[5]? | return false
  let some g := p.fns[8]? | return false
  let some r := p.fns[9]? | return false
  unless p.package == "gate" && f.name.modName == "main" && f.name.name == "draw" &&
      g.name.modName == "selection" && g.name.name == "accepts" &&
      r.name.modName == "@builtin" && r.name.name == "os_random" do return false
  let signature (x : Func) := (x.params,x.ret,x.effects,x.mayDiverge,x.intrinsic,x.body)
  let types (x : Func) : List Ty := x.locals.map (·.ty)
  let ([],.Int .U8,[.Rand],true,none,some body) := signature f | return false
  let [.Array (.Int .U8) 1,.Int .I64,.Int .I64,.Bool,.Bool,.Int .Usize,
    .Int .U8,.Bool,.Int .Usize,.Int .U8] := types f | return false
  let ([⟨0,.Value⟩],.Bool,[],false,none,some
    [⟨.Let 1 (.Binary .Ne (.Copy 0) (.Const (.Int "0" .U8))),0,_⟩,
     ⟨.Return (some (.Copy 1)),1,_⟩]) := signature g | return false
  let [.Int .U8,.Bool] := types g | return false
  let ([⟨0,.RefMut⟩,⟨1,.Value⟩],.Int .I64,[.Rand],false,some (.Host .Random),none) :=
    signature r | return false
  let [.Slice (.Int .U8),.Int .Usize] := types r | return false
  return draw body && (f.locals ++ g.locals ++ r.locals).all (!·.ghost)

private def failCheck {α : Type} (s : String) : IO α := throw (IO.userError s)

def main (args : List String) : IO Unit := do
  let [file] := args | failCheck "expected gate.json"
  let bytes := (← IO.FS.readBinFile file).data.toList
  let some tree := jsonAt (bytes.length+1) bytes | failCheck "invalid Core"
  unless Windows.CoreBytes.encode (bytes.length+1) tree == some (packQuick bytes) do
    failCheck "noncanonical Core"
  let some p := Schema.decode tree | failCheck "malformed program"
  unless matchesGate p do failCheck "different draw or callees"
  let some f := p.fns[5]? | failCheck "missing draw"
  let some g := p.fns[8]? | failCheck "missing predicate"
  let some r := p.fns[9]? | failCheck "missing host"
  let some (init::loop::rest) := f.body | failCheck "missing loop"
  let .While _ _ _ _ (call::tail) _ := loop.kind | failCheck "missing call"
  let body := {call with kind := .Call (some 1) (.Fn 9) [.Mut ⟨0,[]⟩,.Value (.Const (.Int "2" .Usize))] []} :: tail
  let larger := {loop with kind := .While [] (.Const (.Bool true)) [] [] body false}
  let flipped := {g with body := some [
    ⟨.Let 1 (.Binary .Eq (.Copy 0) (.Const (.Int "0" .U8))),0,init.span⟩,
    ⟨.Return (some (.Copy 1)),1,init.span⟩]}
  for fs in [p.fns.set 5 {f with mayDiverge := false},
             p.fns.set 5 {f with body := some (init::larger::rest)},
             p.fns.set 8 flipped,p.fns.set 9 {r with intrinsic := some (.Host .Read)}] do
    if matchesGate {p with fns := fs} then failCheck "accepted changed loop"
  IO.println "gate draw, predicate and random call matched, four changes refused"
