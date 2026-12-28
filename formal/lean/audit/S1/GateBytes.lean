import GateDriveNoWP
import DataBytes

/-! Read the actual branch and loop layout and derive every declaration
    premise used in the repeated host execution from decoded Core. -/
namespace Makoto.S1.GateRaw.Release
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

private def predicateSpans : Raw.Block → Option Spans
  | [⟨.Let 1 (.Binary .Ne (.Copy 0) (.Const (.Int "0" .U8))),0,a⟩,
     ⟨.Return (some (.Copy 1)),1,b⟩] => some (fun i => if i = 0 then a else b)
  | _ => none

private def drawSpans : Raw.Block → Option Spans
  | [⟨.Let 0 (.Repeat (.Const (.Int "0" .U8)) 1),0,a⟩,
     ⟨.While [] (.Const (.Bool true)) [] []
       [⟨.Call (some 1) (.Fn 9) [.Mut ⟨0,[]⟩,.Value (.Const (.Int "1" .Usize))] [],2,c⟩,
        ⟨.Let 2 (.Use (.Copy 1)),3,d⟩,
        ⟨.Let 3 (.Binary .Eq (.Copy 2) (.Const (.Int "0" .I64))),4,e⟩,
        ⟨.If (.Copy 3)
          [⟨.BoundsCheck 5 (.Const (.Int "0" .Usize)) ⟨0,[]⟩,6,g⟩,
           ⟨.Let 6 (.Load ⟨0,[.Index 5]⟩),7,h⟩,
           ⟨.Call (some 7) (.Fn 8) [.Value (.Copy 6)] [],8,i⟩,
           ⟨.Let 4 (.Use (.Copy 7)),9,j⟩]
          [⟨.Let 4 (.Use (.Const (.Bool false))),10,k⟩],5,f⟩,
        ⟨.If (.Copy 4) [⟨.Break 0,12,m⟩] [],11,l⟩] false,1,b⟩,
     ⟨.BoundsCheck 8 (.Const (.Int "0" .Usize)) ⟨0,[]⟩,13,n⟩,
     ⟨.Let 9 (.Load ⟨0,[.Index 8]⟩),14,o⟩,
     ⟨.Return (some (.Copy 9)),15,r⟩] =>
       some (fun x => [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,r][x]?.getD a)
  | _ => none

private theorem predicateExact {code : Raw.Block} {sp : Spans} (ok : predicateSpans code = some sp) :
    code = predicate sp := by
  unfold predicateSpans at ok
  split at ok <;> cases ok
  rfl

private theorem drawExact {code : Raw.Block} {sp : Spans} (ok : drawSpans code = some sp) :
    code = drawCode sp := by
  unfold drawSpans at ok
  split at ok <;> cases ok
  rfl

private def rightSite (a : HostLive.Site) : Bool :=
  decide (a.op = .Random ∧ a.dst = 1 ∧ a.callee = 9 ∧
    a.actuals = [.buffer 0 [0],.scalar .Usize 1] ∧ a.slot = some 0 ∧ a.old = [0])

private theorem exactSite {a : HostLive.Site} (ok : rightSite a = true) :
    a = GateLive.site [0] := by
  cases a
  simp [rightSite] at ok
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := ok
  rfl

private def rightStore (s : Store) : Bool :=
  decide (s.locals = initial.locals) && s.retired.isEmpty && s.tickets.isEmpty

private theorem exactStore {s : Store} (ok : rightStore s = true) : s = initial := by
  cases s
  simp [rightStore] at ok
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := ok
  rfl

private def argument : List Param → Bool
  | [⟨0,.Value⟩] => true
  | _ => false

private theorem exactArg {xs : List Param} (ok : argument xs = true) : xs = [⟨0,.Value⟩] := by
  unfold argument at ok
  split at ok <;> first | contradiction | rfl

def shapeOK (p : Schema.Program) : Bool :=
  match p.fns[5]?, p.fns[8]?, p.fns[9]? with
  | some f, some g, some host =>
    f.params.isEmpty && decide (f.ret = .Int .U8) &&
    (f.body.bind drawSpans).isSome && (g.body.bind predicateSpans).isSome &&
    argument g.params && decide (g.ret = .Bool) && Calls.signature g &&
    decide (g.locals.length = 2) && host.body.isNone &&
    Raw.Full.checked f 5 && Raw.Full.checked f 8 &&
    (Calls.prepare p f []).any rightStore &&
    (HostLive.prepare p f first GateLive.kind).any rightSite &&
    Typed.layout f g && Drive.bodyless p
  | _,_,_ => false

private theorem anyTrue {α : Type} {xs : Option α} {b : α → Bool} :
    xs.any b = true ↔ ∃ x, xs = some x ∧ b x = true := by
  cases xs <;> simp

theorem shape {p : Schema.Program} (ok : shapeOK p = true) :
    ∃ f g sp gp, Typed.Decl p f g sp gp ∧ Drive.bodyless p = true := by
  unfold shapeOK at ok
  split at ok <;> try contradiction
  rename_i f g host caller pred builtin
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff,Option.isNone_iff_eq_none,
    Option.isSome_iff_exists,Option.bind_eq_some_iff,anyTrue] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨args,ret⟩,⟨sp,code,body,draw⟩⟩,⟨gp,test,other,accept⟩⟩,param⟩,bool⟩,
      sig⟩,size⟩,absent⟩,five⟩,eight⟩,⟨s,init,store⟩⟩,⟨a,prep,site⟩⟩,typed⟩,hosts⟩ := ok
  rw [drawExact draw] at body
  rw [predicateExact accept] at other
  rw [exactStore store] at init
  rw [exactSite site] at prep
  exact ⟨f,g,sp,gp,⟨⟨caller,body,args,ret,init,five,eight,pred,other,sig,exactArg param,
    size,bool,⟨host,builtin,absent⟩,prep⟩,typed⟩,hosts⟩

end Makoto.S1.GateRaw.Release
