import EchoParentListen

/-! Recover the actual branches, with their original spans. The
    constructor and handle window between the two lists is linked
    separately through EchoShared.extract. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoParent
open Schema Raw Raw.Full Raw.Full.Goal
open EchoReceive (put putOther copy numberLive bitLive)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {m : Calls.State} {s t : Store}
    {obs : Machine.Obs} {w : Effects.World} {rs : Machine.Tape obs} {v : Full.Value}
    {i j : Nat} {x y : Int}

def kinds (b : Block) := b.map fun x => (x.site,x.kind)

def before (a : FailureSpans) : List (Nat × StmtKind) :=
  [(0,.Call (some 0) (.Fn 8) [] []),(1,.Let 1 (.Use (.Copy 0))),
   (2,.Call (some 2) (.Fn 9) [] []),(3,.Let 3 (.Use (.Copy 2))),
   (4,listenOp),(5,.Let 5 (.Use (.Copy 4))),(6,.Let 6 (negative 5)),
   (7,.If (.Copy 6) (failure a) []),(11,.Call (some 7) (.Fn 15) [] [])]

private def readers : Block → Option Block
  | ⟨.Call (some 0) (.Fn 8) [] [],0,_⟩ :: ⟨.Let 1 (.Use (.Copy 0)),1,_⟩ ::
    ⟨.Call (some 2) (.Fn 9) [] [],2,_⟩ :: ⟨.Let 3 (.Use (.Copy 2)),3,_⟩ :: rest => some rest
  | _ => none

private def bindHost : Block → Option Block
  | ⟨.Call (some 4) (.Fn 27) [.Const 5,.Value (.Const (.Int "9" .Usize)),.Value (.Copy 1),
       .Value (.Const (.Int "128" .U32))] [],4,_⟩ :: ⟨.Let 5 (.Use (.Copy 4)),5,_⟩ ::
    ⟨.Let 6 (.Binary .Lt (.Copy 5) (.Const (.Int "0" .I64))),6,_⟩ :: rest => some rest
  | _ => none

private def choose : Block → Option FailureSpans
  | [⟨.If (.Copy 6) [⟨.Call none (.Fn 3) [.Value (.Const (.Bytes bs))] [],8,a⟩,
       ⟨.Call none (.Fn 4) [] [],9,b⟩,⟨.Return (some (.Const (.Int "1" .U8))),10,c⟩] [],7,_⟩,
     ⟨.Call (some 7) (.Fn 15) [] [],11,_⟩] => if bs = diagnostic then some ⟨a,b,c⟩ else none
  | _ => none

def opening (code : Block) := ((readers code).bind bindHost).bind choose

theorem openingExact {code : Block} {a : FailureSpans} (ok : opening code = some a) :
    kinds code = before a := by
  have hd {x y} (yes : readers x = some y) : kinds x = (before a).take 4 ++ kinds y := by
    unfold readers at yes
    split at yes <;> cases yes
    rfl
  have middle {x y} (yes : bindHost x = some y) :
      kinds x = ((before a).drop 4).take 3 ++ kinds y := by
    unfold bindHost at yes
    split at yes <;> cases yes
    rfl
  have last {x} (yes : choose x = some a) : kinds x = (before a).drop 7 := by
    unfold choose at yes
    split at yes <;> try contradiction
    split at yes <;> try contradiction
    rename_i eq
    rw [eq]
    cases yes
    rfl
  simp only [opening,Option.bind_eq_some_iff] at ok
  obtain ⟨y,⟨x,one,two⟩,three⟩ := ok
  rw [hd one,middle two,last three]
  rfl

def setupOps (a : SetupSpans) : List (Nat × StmtKind) :=
  [(25,.Let 18 (testZero .Eq)),(26,.If (.Copy 18) (noWake a) (wake a)),
   (30,.Let 21 (.Use (.Copy 19))),(31,.Let 22 zero)]

def setup : Block → Option SetupSpans
  | [⟨.Let 18 (.Binary .Eq (.Copy 3) (.Const (.Int "0" .U64))),25,_⟩,
     ⟨.If (.Copy 18) [⟨.Let 19 (.Use (.Const (.Int "0" .U64))),27,x⟩]
       [⟨.Call (some 20) (.Fn 35) [] [],28,y⟩,⟨.Let 19 (.Use (.Copy 20)),29,z⟩],26,_⟩,
     ⟨.Let 21 (.Use (.Copy 19)),30,_⟩,⟨.Let 22 (.Use (.Const (.Int "0" .U64))),31,_⟩] => some ⟨x,y,z⟩
  | _ => none

theorem setupExact {code : Block} {a : SetupSpans} (ok : setup code = some a) :
    kinds code = setupOps a := by
  unfold setup at ok
  split at ok <;> cases ok
  rfl

def loopOps (a : Spans) : List (Nat × StmtKind) :=
  [(33,.Let 23 (testZero .Ne)),(34,.If (.Copy 23) (onCode a) (offCode a)),
   (38,.If (.Copy 24) (doneCode a) []),(40,acceptOp),(41,.Let 27 (.Use (.Copy 26))),
   (42,.Let 28 (negative 27)),(43,.If (.Copy 28) (retryCode a) [])]

private def testHead : Block → Option (Schema.Span × Schema.Span × Schema.Span × Schema.Span × Block)
  | ⟨.Let 23 (.Binary .Ne (.Copy 3) (.Const (.Int "0" .U64))),33,_⟩ ::
    ⟨.If (.Copy 23)
       [⟨.Let 25 (.Binary .Ge (.Copy 22) (.Copy 3)),35,a⟩,⟨.Let 24 (.Use (.Copy 25)),36,b⟩]
       [⟨.Let 24 (.Use (.Const (.Bool false))),37,c⟩],34,_⟩ ::
    ⟨.If (.Copy 24) [⟨.Break 0,39,d⟩] [],38,_⟩ :: rest => some (a,b,c,d,rest)
  | _ => none

private def reply : Block → Option Schema.Span
  | [⟨.Call (some 26) (.Fn 25) [.Value (.Copy 5),
       .Value (.Const (.Int "18446744073709551615" .U64))] [],40,_⟩,
     ⟨.Let 27 (.Use (.Copy 26)),41,_⟩,
     ⟨.Let 28 (.Binary .Lt (.Copy 27) (.Const (.Int "0" .I64))),42,_⟩,
     ⟨.If (.Copy 28) [⟨.Continue 0,44,e⟩] [],43,_⟩] => some e
  | _ => none

def loop (code : Block) : Option Spans := do
  let (a,b,c,d,z) ← testHead code
  return ⟨a,b,c,d,← reply z⟩

theorem loopExact {code : Block} {a : Spans} (ok : loop code = some a) :
    kinds code = loopOps a := by
  have hd {x y} (yes : testHead x = some (a.ge,a.copy,a.off,a.done,y)) :
      kinds x = (loopOps a).take 3 ++ kinds y := by
    unfold testHead at yes
    split at yes <;> cases yes
    rfl
  have last {x} (yes : reply x = some a.retry) : kinds x = (loopOps a).drop 3 := by
    unfold reply at yes
    split at yes <;> cases yes
    rfl
  simp only [loop,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨⟨ge,copy,off,exit,tail⟩,one,e,two,rfl⟩ := ok
  rw [hd one,last two]
  rfl

#print axioms openingExact
#print axioms setupExact
#print axioms loopExact
end Makoto.S1.HostLive.StaticFlow.EchoParent
