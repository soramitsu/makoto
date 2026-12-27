import EchoRecordBase

/-! Precise statement shapes of the two callbacks, independently of
    source locations. Both counters use the same saturating block. -/
namespace Makoto.S1.EchoLock.Record
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def typeCheck (g : Func) : Bool :=
  match (g.locals.map (·.ty) : List Schema.Ty) with
  | [.Refined 2,.Int .U64,.Int .U64,.Int .U64,.Int .U64,.Bool,.Int .U64,.Int .U64,.Int .U64,
     .Int .U64,.Int .U64,.Bool,.Int .U64,.Int .U64,.Int .U64,.Bool,.Int .U64,.Int .U64] => true
  | _ => false

def modeCheck (g : Func) : Bool :=
  match g.params,g.ret with
  | [⟨0,.RefMut⟩,⟨1,.Value⟩,⟨2,.Value⟩],.Unit => true
  | _,_ => false

def closureSpans : Block → Option Spans
  | [⟨.Call none (.Fn 16) [.Mut ⟨0,[]⟩,.Value (.Copy 1),.Value (.Copy 2)] [],0,a⟩,
     ⟨.Return none,1,b⟩] => some (fun i => if i = 0 then a else b)
  | _ => none

def recordSpans : Block → Option Spans
  | [⟨.Let 3 (.Load ⟨0,[.Field 0]⟩),0,a⟩,
     ⟨.Let 4 (.Binary .Sub (.Const (.Int "18446744073709551615" .U64)) (.Copy 1)),1,b⟩,
     ⟨.Let 5 (.Binary .Le (.Copy 3) (.Copy 4)),2,c⟩,
     ⟨.If (.Copy 5)
       [⟨.Let 7 (.Load ⟨0,[.Field 0]⟩),4,e⟩,
        ⟨.Let 6 (.Binary .Add (.Copy 7) (.Copy 1)),5,f⟩]
       [⟨.Let 6 (.Use (.Const (.Int "18446744073709551615" .U64))),6,g⟩],3,d⟩,
     ⟨.Let 8 (.Use (.Copy 6)),7,h⟩,
     ⟨.Let 9 (.Load ⟨0,[.Field 1]⟩),8,i⟩,
     ⟨.Let 10 (.Binary .Sub (.Const (.Int "18446744073709551615" .U64)) (.Copy 2)),9,j⟩,
     ⟨.Let 11 (.Binary .Le (.Copy 9) (.Copy 10)),10,k⟩,
     ⟨.If (.Copy 11)
       [⟨.Let 13 (.Load ⟨0,[.Field 1]⟩),12,m⟩,
        ⟨.Let 12 (.Binary .Add (.Copy 13) (.Copy 2)),13,n⟩]
       [⟨.Let 12 (.Use (.Const (.Int "18446744073709551615" .U64))),14,o⟩],11,l⟩,
     ⟨.Let 14 (.Use (.Copy 12)),15,r⟩,
     ⟨.Let 15 (.Binary .Le (.Copy 14) (.Copy 8)),16,s⟩,
     ⟨.If (.Copy 15) [⟨.Let 16 (.Use (.Copy 14)),18,u⟩]
       [⟨.Let 16 (.Use (.Copy 8)),19,v⟩],17,t⟩,
     ⟨.Let 17 (.Use (.Copy 16)),20,w⟩,
     ⟨.Assign ⟨0,[.Field 0]⟩ (.Copy 8),21,x⟩,⟨.Assign ⟨0,[.Field 1]⟩ (.Copy 17),22,y⟩,
     ⟨.Return none,23,z⟩] =>
       some fun index => [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,r,s,t,u,v,w,x,y,z][index]?.getD a
  | _ => none

theorem recordExact {block : Block} {sp : Spans} (ok : recordSpans block = some sp) :
    block = code sp := by
  unfold recordSpans at ok
  split at ok <;> cases ok
  rfl

theorem closureExact {block : Block} {sp : Spans} (ok : closureSpans block = some sp) :
    block = closureCode sp := by
  unfold closureSpans at ok
  split at ok <;> cases ok
  rfl

def recognized (p : Schema.Program) : Bool :=
  (StatsRefinement.recognize p 2).any (fun d => d.base == 1 && decide (d.word = .U64)) &&
  (p.fns[13]?).any (fun f => closure f && (f.body.bind closureSpans).isSome) &&
  (p.fns[16]?).any (fun g => Calls.signature g && modeCheck g && typeCheck g &&
    (g.body.bind recordSpans).isSome)

theorem structural {p : Schema.Program} (ok : recognized p = true) :
    ∃ f g fp gp, Shape p f g fp gp := by
  simp only [recognized,Bool.and_eq_true,Option.any_eq_true,Option.isSome_iff_exists,
    Option.bind_eq_some_iff,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨base,ty⟩,decl,rfl,rfl⟩,f,root,valid,fp,fb,main,body⟩,
    g,helper,⟨⟨sig,mode⟩,locals⟩,gp,gb,sub,record⟩ := ok
  simp only [closure,Bool.and_eq_true] at valid
  obtain ⟨⟨⟨⟨⟨⟨head,_⟩,_⟩,_⟩,_⟩,ghosts⟩,types⟩ := valid
  unfold signature at head
  unfold modeCheck at mode
  unfold typeCheck at locals
  split at head <;> try contradiction
  split at mode <;> try contradiction
  split at locals <;> try contradiction
  split at types <;> try contradiction
  rw [closureExact body] at main
  rw [recordExact record] at sub
  exact ⟨f,g,fp,gp,decl,root,main,by assumption,by assumption,by assumption,ghosts,
    helper,sub,by assumption,by assumption,by assumption,sig⟩

end Makoto.S1.EchoLock.Record
