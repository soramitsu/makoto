import EchoReceiveRun
import DataBytes

/-! Locate the data trace in the actual outer loop. The instruction
    list retains the break's span, including the original branch arms. -/
namespace Makoto.S1.Raw.Full.Goal.EchoReceive
open Schema HostLive
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

def block (f : Func) : Option Block := do
  let body ← f.body
  let ⟨.While _ _ _ _ outer _,3,_⟩ ← body[3]? | none
  return (outer.drop 4).take 9

def recognize : Block → Option Schema.Span
  | [⟨.Let 10 (.Binary .Sub (.Const (.Int "4096" .Usize)) (.Copy 5)),10,_⟩,
     ⟨.Call (some 11) (.Fn 29) [.Value (.Copy 0),.Mut ⟨4,[]⟩,.Value (.Copy 5),.Value (.Copy 10),
        .Value (.Const (.Int "18446744073709551615" .U64))] [],11,_⟩,
     ⟨.Let 12 (.Use (.Copy 11)),12,_⟩,
     ⟨.Let 13 (.Binary .Le (.Copy 12) (.Const (.Int "0" .I64))),13,_⟩,
     ⟨.If (.Copy 13) [⟨.Break 0,15,span⟩] [],14,_⟩,
     ⟨.Let 14 (.Cast (.Copy 12) .Usize false),16,_⟩,
     ⟨.Let 15 (.Binary .Add (.Copy 5) (.Copy 14)),17,_⟩,
     ⟨.Assign ⟨5,[]⟩ (.Copy 15),18,_⟩,
     ⟨.Let 16 (.Cast (.Copy 12) .U64 false),19,_⟩] => some span
  | _ => none

theorem exactCode {code : Block} {span : Schema.Span} (ok : recognize code = some span) :
    code.map (fun x => (x.site,x.kind)) = beginOps span ++ continueOps := by
  unfold recognize at ok
  split at ok <;> cases ok
  rfl

structure Site (p : Schema.Program) (f : Func) (span : Schema.Span) : Prop where
  worker : p.fns[7]? = some f
  types : declared p f = true
  instructions : ∃ code, block f = some code ∧
    code.map (fun x => (x.site,x.kind)) = beginOps span ++ continueOps

def verify (p : Schema.Program) : Bool :=
  p.fns[7]?.any fun f => declared p f && ((block f).bind recognize).isSome

variable {p : Schema.Program} {f : Func} {span : Schema.Span}

theorem verified (ok : verify p = true) : ∃ f span, Site p f span := by
  simp only [verify,Option.any_eq_true,Bool.and_eq_true,Option.isSome_iff_exists,Option.bind_eq_some_iff] at ok
  obtain ⟨f,fn,decl,span,code,body,yes⟩ := ok
  exact ⟨f,span,fn,decl,code,body,exactCode yes⟩

theorem Site.trace {m : Calls.State} {fd : Int} {s : Store} {bs : Host.Bytes} {u : Nat}
    {obs : Machine.Obs} (point : Site p f span) (active : m.live.fid = 7) (views : m.live.views = [])
    (input : InputsOK s fd bs u) (w : Effects.World) (rs : Machine.Tape obs) :
    let a := site fd bs u
    let r := (rs 0 a).val
    ∃ out, Trace p (path span (decide (r.status ≤ 0))) ⟨Machine.put m s,w,rs⟩
      ⟨Machine.put m out,Host.charge a.call.op w,Machine.tail rs⟩ ∧ Result fd bs u r out :=
  execute (f := f) ⟨point.worker,active,views,point.types⟩ input span w rs

def decode (bs : List UInt8) : Option Schema.Program := do
  let tree ← Raw.jsonAt (bs.length+1) bs
  guard (Windows.CoreBytes.encode (bs.length+1) tree = some (Raw.packQuick bs))
  Schema.decode tree

def verifyBytes (bs : List UInt8) : Bool := (decode bs).any verify

theorem fromBytes {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p, decodeAll bs = some p ∧ (∀ q, Represents bs q ↔ q = p) ∧ ∃ f span, Site p f span := by
  obtain ⟨p,read,yes⟩ := (Option.any_eq_true ..).mp ok
  have exact : decodeAll bs = some p := by
    simpa only [decode,decodeAll,decodeAt,packQuickEq] using read
  exact ⟨p,exact,uniqueAt exact,verified yes⟩

#print axioms fromBytes
#print axioms Site.trace
end Makoto.S1.Raw.Full.Goal.EchoReceive
