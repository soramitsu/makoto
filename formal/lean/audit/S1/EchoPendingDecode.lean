import EchoPendingCount

/-! Check the accept loop, the worker signal following its increment
    and the call targets at this projection boundary. The previous
    decoders check the shared transfer, atomic calls and poll guard. -/

namespace Makoto.S1.EchoCounter
open Schema EchoShared SharedCells Tasks Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4000000

set_option maxRecDepth 8192

def loopHead : Raw.Block → Bool
  | [⟨.Let 23 (.Binary .Ne (.Copy 3) (.Const (.Int "0" .U64))),33,_⟩,
     ⟨.If (.Copy 23)
       [⟨.Let 25 (.Binary .Ge (.Copy 22) (.Copy 3)),35,_⟩,⟨.Let 24 (.Use (.Copy 25)),36,_⟩]
       [⟨.Let 24 (.Use (.Const (.Bool false))),37,_⟩],34,_⟩,
     ⟨.If (.Copy 24) [⟨.Break 0,39,_⟩] [],38,_⟩,
     ⟨.Call (some 26) (.Fn 25) [.Value (.Copy 5),
       .Value (.Const (.Int "18446744073709551615" .U64))] [],40,_⟩,
     ⟨.Let 27 (.Use (.Copy 26)),41,_⟩,
     ⟨.Let 28 (.Binary .Lt (.Copy 27) (.Const (.Int "0" .I64))),42,_⟩,
     ⟨.If (.Copy 28) [⟨.Continue 0,44,_⟩] [],43,_⟩,
     ⟨.Let 29 (.Binary .Lt (.Copy 22) (.Const (.Int "18446744073709551615" .U64))),45,_⟩,
     ⟨.If (.Copy 29)
       [⟨.Let 30 (.Binary .Add (.Copy 22) (.Const (.Int "1" .U64))),47,_⟩]
       [⟨.Let 30 (.Use (.Copy 22)),48,_⟩],46,_⟩,
     ⟨.Assign ⟨22,[]⟩ (.Copy 30),49,_⟩] => true
  | _ => false

def entryLoop (g : Func) : Bool := Id.run do
  let some b := g.body | return false
  let [⟨.Let 18 (.Binary .Eq (.Copy 3) (.Const (.Int "0" .U64))),25,_⟩,
      ⟨.If (.Copy 18) [⟨.Let 19 (.Use (.Const (.Int "0" .U64))),27,_⟩]
        [⟨.Call (some 20) (.Fn 35) [] [],28,_⟩,⟨.Let 19 (.Use (.Copy 20)),29,_⟩],26,_⟩,
      ⟨.Let 21 (.Use (.Copy 19)),30,_⟩,⟨.Let 22 (.Use (.Const (.Int "0" .U64))),31,_⟩,
      ⟨.While [] (.Const (.Bool true)) [] [] loop _,32,_⟩,
      ⟨.Call (some 44) (.Fn 28) [.Value (.Copy 5)] [],65,_⟩,
      ⟨.Let 45 (.Use (.Copy 44)),66,_⟩,⟨.While ..,67,_⟩,_,_,_] := b.drop 17 | return false
  return loopHead (loop.take 10) && localTypes g [(3,.Int .U64),(5,.Int .I64),
    (18,.Bool),(19,.Int .U64),(20,.Int .U64),(23,.Bool),(24,.Bool),(25,.Bool),
    (26,.Int .I64),(28,.Bool),(29,.Bool),(30,.Int .U64),(44,.Int .I64),(45,.Int .I64)]

def intrinsicAt (p : Schema.Program) (i : Nat) := p.fns[i]?.bind (fun g => g.intrinsic)

def signal (p : Schema.Program) : Bool := Id.run do
  let some b := p.fns[7]?.bind (·.body) | return false
  let [⟨.Let 36 (.Use (.Copy 35)),53,_⟩,
      ⟨.Let 37 (.Binary .Ne (.Copy 3) (.Const (.Int "0" .U64))),54,_⟩,
      ⟨.If (.Copy 37) [⟨.Call none (.Fn 38) [.Value (.Copy 3)] [],56,_⟩] [],55,_⟩,
      ⟨.Drop ⟨2,[]⟩,57,_⟩,⟨.Drop ⟨1,[]⟩,58,_⟩,⟨.Return none,59,_⟩] := b.drop 7
    | return false
  let some (.Sync .TaskUnpark) := intrinsicAt p 38 | return false
  let some (.Sync .TaskCurrent) := intrinsicAt p 35 | return false
  let some (.Sync .TaskDetach) := intrinsicAt p 36 | return false
  let some (.Sync .TaskPark) := intrinsicAt p 37 | return false
  let some (.Host .NetClose) := intrinsicAt p 28 | return false
  let some (.Host .Accept) := intrinsicAt p 25 | return false
  return true

def executable (p : Schema.Program) :=
  accepts p && signal p && (p.fns[10]?).any entryLoop

def review (bs : List UInt8) := (EchoLock.decode bs).any executable

theorem reviewed {bs : List UInt8} (ok : review bs = true) :
    ∃ p g f, (∀ q, Raw.Represents bs q ↔ q = p) ∧ executable p = true ∧
      p.fns[10]? = some g ∧ entryLoop g = true ∧ locations p = some f ∧
      ∀ a, recognize (f a) = some a := by
  simp only [review,Option.any_eq_true] at ok
  obtain ⟨p,read,holds⟩ := ok
  have h := holds
  simp only [executable,accepts,Bool.and_eq_true,Option.any_eq_true,List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨_,f,loc,all⟩,_⟩,g,entry,good⟩ := h
  rw [EchoLock.decodeExact] at read
  refine ⟨p,g,f,Raw.uniqueAt read,holds,entry,good,loc,fun a => all a ?_⟩
  cases a <;> simp

#print axioms reviewed
end Makoto.S1.EchoCounter
