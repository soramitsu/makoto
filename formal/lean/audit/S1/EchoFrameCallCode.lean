import EchoFrameCallRun

/-! Recover the exact header and call region from the released worker,
    retaining the spans on both nested exits. -/
namespace Makoto.S1.Raw.Full.Goal.EchoFrameCall
open Schema HostLive
open EchoReceive (Free put putOther Caller Trace copy)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {m : Calls.State} {s t : Store}
  {fd : Int} {xs : List Int} {u k i : Nat} {v : Full.Value} {obs : Machine.Obs}
  {rs : Machine.Tape obs} {w : Effects.World}

open HostLive.StaticFlow

def sites (a : Spans) : List (Nat × StmtKind) :=
  [(24,checkOp),(25,frameOp),(26,.Let 23 (.Use (.Copy 22))),(27,.Let 24 small),
   (28,.If (.Copy 24) (shortArm a) []),(30,.Let 25 long),
   (31,.If (.Copy 25) (longArm a) []),(34,.Let 26 record),(35,sendOp)]

private def opening : Block → Option Block
  | ⟨.RangeCheck ⟨4,[]⟩ (.Const (.Int "0" .Usize)) (.Copy 5) 20 21,24,_⟩ ::
    ⟨.Call (some 22) (.Fn 20) [.Shared ⟨4,[.Range 20 21]⟩,.Value (.Const (.Int "4096" .Usize))] [],25,_⟩ ::
    ⟨.Let 23 (.Use (.Copy 22)),26,_⟩ :: rest => some rest
  | _ => none

private def zero : Block → Option (Schema.Span × Block)
  | ⟨.Let 24 (.Binary .Eq (.Copy 23) (.Const (.Int "0" .Usize))),27,_⟩ ::
    ⟨.If (.Copy 24) [⟨.Break 0,29,a⟩] [],28,_⟩ :: rest => some (a,rest)
  | _ => none

private def overflow : Block → Option (Schema.Span × Schema.Span × Block)
  | ⟨.Let 25 (.Binary .Eq (.Copy 23) (.Const (.Int "18446744073709551615" .Usize))),30,_⟩ ::
    ⟨.If (.Copy 25) [⟨.Assign ⟨18,[]⟩ (.Const (.Bool true)),32,b⟩,⟨.Break 0,33,c⟩] [],31,_⟩ ::
    rest => some (b,c,rest)
  | _ => none

private def sending : Block → Bool
  | [⟨.Let 26 (.Struct 0 [.Const (.Int "0" .Usize),.Const (.Int "0" .Usize),.Const (.Int "0" .I64)]),34,_⟩,
     ⟨.Call (some 27) (.Fn 5) [.Value (.Copy 0),.Shared ⟨4,[]⟩,.Value (.Copy 23),.Mut ⟨26,[]⟩] [],35,_⟩] => true
  | _ => false

def recognize (code : Block) : Option Spans := do
  let r ← opening code
  let (a,t) ← zero r
  let (b,c,z) ← overflow t
  if sending z then some ⟨a,b,c⟩ else none

def kinds (code : Block) := code.map fun x => (x.site,x.kind)

theorem exactCode {code : Block} {a : Spans} (ok : recognize code = some a) : kinds code = sites a := by
  have h1 {c t} (yes : opening c = some t) :
      kinds c = [(24,checkOp),(25,frameOp),(26,.Let 23 (.Use (.Copy 22)))] ++ kinds t := by
    unfold opening at yes
    split at yes <;> cases yes
    rfl
  have h2 {c t} (yes : zero c = some (a.short,t)) :
      kinds c = [(27,.Let 24 small),(28,.If (.Copy 24) (shortArm a) [])] ++ kinds t := by
    unfold zero at yes
    split at yes <;> cases yes
    rfl
  have h3 {c t} (yes : overflow c = some (a.stop,a.exit,t)) :
      kinds c = [(30,.Let 25 long),(31,.If (.Copy 25) (longArm a) [])] ++ kinds t := by
    unfold overflow at yes
    split at yes <;> cases yes
    rfl
  have h4 {c} (yes : sending c = true) :
      kinds c = [(34,.Let 26 record),(35,sendOp)] := by
    unfold sending at yes
    split at yes <;> cases yes
    rfl
  simp only [recognize,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨r,one,⟨short,t⟩,two,⟨stop,exit,z⟩,three,check⟩ := ok
  split at check
  · rename_i four
    cases check
    rw [h1 one,h2 two,h3 three,h4 four]
    rfl
  · contradiction

def verify (p : Schema.Program) : Bool :=
  Worker.check p && (p.fns[7]?.any fun f =>
    EchoReceive.declared p f && Full.checked f 20 && Full.checked f 21 &&
    Calls.writable f 18 && (Worker.instructions f).any (fun code => (recognize (code.take 9)).isSome)) &&
    p.fns[20]?.any (frameOK p) && p.fns[5]?.any (sendOK p)

def verifyBytes (bs : List UInt8) : Bool := (EchoReceive.decode bs).any verify

structure Site (p : Schema.Program) (f frame sender : Func) (a : Spans) : Prop where
  worker : p.fns[7]? = some f
  types : EchoReceive.declared p f = true
  access : Access p f frame sender
  code : ∃ body, Worker.Loop p f body ∧
    (body.take 9).map (fun x => (x.site,x.kind)) = sites a

theorem verified (ok : verify p = true) : ∃ f frame sender a, Site p f frame sender a := by
  simp only [verify,Bool.and_eq_true,Option.any_eq_true,Option.isSome_iff_exists] at ok
  obtain ⟨⟨⟨worker,f,fn,⟨⟨⟨decl,lo⟩,hi⟩,stop⟩,body,index,a,code⟩,frame,found,frameOK⟩,sender,snd,sendOK⟩ := ok
  obtain ⟨g,inner,loop⟩ := Worker.verified worker
  cases Option.some.inj (fn.symm.trans loop.worker)
  cases Option.some.inj (index.symm.trans loop.code)
  exact ⟨_,_,_,a,fn,decl,⟨lo,hi,stop,found,frameOK,snd,sendOK⟩,_,loop,exactCode code⟩

theorem fromBytes {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p, decodeAll bs = some p ∧ (∀ q, Represents bs q ↔ q = p) ∧
      ∃ f frame sender a, Site p f frame sender a := by
  obtain ⟨p,read,yes⟩ := (Option.any_eq_true ..).mp ok
  have exact : decodeAll bs = some p := by
    simpa only [EchoReceive.decode,decodeAll,decodeAt,packQuickEq] using read
  exact ⟨p,exact,uniqueAt exact,verified yes⟩

#print axioms fromBytes
end Makoto.S1.Raw.Full.Goal.EchoFrameCall
