import HostPrefixRun
import DataBytes

/-! Executable recognizer for the body and its operand declarations.
    The proof uses the program decoded from the input bytes. -/
namespace Makoto.S1.HostPrefix
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def arguments : List Param → Bool
  | [⟨0,.Ref⟩,⟨1,.Ref⟩,⟨2,.Ref⟩,⟨3,.RefMut⟩] => true
  | _ => false

def declarations : List LocalDecl → Bool
  | [⟨.Source "key" 0,.Slice (.Int .U8),false,false,⟨0,1324,1334⟩⟩,
     ⟨.Source "message" 0,.Slice (.Int .U8),false,false,⟨0,1336,1350⟩⟩,
     ⟨.Source "domain" 0,.Slice (.Int .U8),false,false,⟨0,1352,1365⟩⟩,
     ⟨.Source "out" 0,.Slice (.Int .U8),false,false,⟨0,1367,1381⟩⟩,
     ⟨.Temp 0,.Int .I64,false,false,⟨0,1396,1453⟩⟩] => true
  | _ => false

def instructions : Option Raw.Block → Bool
  | some [⟨.Call (some 4) (.Fn 10)
      [.Shared ⟨0,[]⟩,.Shared ⟨1,[]⟩,.Value (.Const (.Int "3" .Usize)),
       .Shared ⟨2,[]⟩,.Const 2,.Mut ⟨3,[]⟩] [],0,⟨0,1396,1453⟩⟩,
     ⟨.Return (some (.Copy 4)),1,⟨0,1396,1453⟩⟩] => true
  | _ => false

def accepts (p : Schema.Program) : Bool :=
  match p.fns[7]?,p.fns[10]? with
  | some f,some g =>
    arguments f.params && declarations f.locals && instructions f.body &&
    decide (f.ret = .Int .I64) && f.effects.isEmpty &&
    HostSignatures.accepts .BlsSign g && decide (Constant.bytes p 2 = some [97,117,103])
  | _,_ => false

private theorem paramsEq {ls : List Param} (ok : arguments ls = true) : ls = params := by
  unfold arguments at ok
  split at ok <;> first | contradiction | rfl

private theorem localsEq {ls : List LocalDecl} (ok : declarations ls = true) : ls = locals := by
  unfold declarations at ok
  split at ok <;> first | contradiction | rfl

private theorem bodyEq {bs : Option Raw.Block} (ok : instructions bs = true) : bs = some body := by
  unfold instructions at ok
  split at ok <;> first | contradiction | rfl

theorem acceptsIff {p : Schema.Program} : accepts p = true ↔ ∃ f g, Signature p f g := by
  constructor
  · unfold accepts
    intro ok
    split at ok <;> try contradiction
    rename_i f g caller callee
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff] at ok
    obtain ⟨⟨⟨⟨⟨⟨ps,ds⟩,bs⟩,ret⟩,eff⟩,op⟩,lit⟩ := ok
    exact ⟨f,g,caller,callee,paramsEq ps,localsEq ds,bodyEq bs,ret,eff,op,lit⟩
  · rintro ⟨f,g,h⟩
    simp only [accepts,h.caller,h.callee,h.params,h.locals,h.body,h.ret,h.effects,h.builtin,h.literal]
    rfl

def read (bs : List UInt8) : Option Schema.Program := do
  let j ← Raw.jsonAt (bs.length+1) bs
  guard (Windows.CoreBytes.encode (bs.length+1) j = some (Raw.packQuick bs))
  Schema.decode j

theorem canonical (bs : List UInt8) : read bs = Raw.decodeAll bs := by
  simp only [read,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq]

def verify (bs : List UInt8) : Bool := (read bs).any accepts

theorem verified {bs : List UInt8} (ok : verify bs = true) :
    ∃ p f g, Raw.decodeAll bs = some p ∧ Raw.Represents bs p ∧ Signature p f g := by
  unfold verify at ok
  rw [canonical] at ok
  cases decoded : Raw.decodeAll bs with
  | none => simp [decoded] at ok
  | some p =>
    rw [decoded] at ok
    obtain ⟨f,g,h⟩ := acceptsIff.mp (show accepts p = true from ok)
    exact ⟨p,f,g,rfl,Raw.represents decoded,h⟩

end Makoto.S1.HostPrefix
