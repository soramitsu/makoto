import HostOperands

/-! Small kernel checks of the executable reader. Each range refusal changes
    a bound, an index, the declaration or one of the checked coordinates. -/
namespace Makoto.S1.HostLive.OperandCases
open Raw Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

private def loc : Schema.Span := ⟨0,0,0⟩
private def val (x : String) : Schema.Spec := ⟨.Int x,.Int .U8,loc⟩
private def lit (x : String) : Schema.ConstDef :=
  let t := Schema.Ty.Array (.Int .U8) 1
  ⟨⟨"test","bytes"⟩,t,⟨.Array [val x],t,loc⟩,false,loc⟩
private def p : Schema.Program := ⟨"test",[],[],[lit "255",lit "256"],[],[],[],[],none⟩

private def decl (ty : Schema.Ty) : Schema.LocalDecl := ⟨.Temp 0,ty,false,false,loc⟩
private def us := decl (.Int .Usize)
private def arr := decl (.Array (.Int .U8) 4)
private def slice := decl (.Slice (.Int .U8))

private def f : Schema.Func := {
  name := ⟨"test","host"⟩
  isPublic := false
  test := false
  inlineAlways := false
  clearRegisters := false
  contractCases := []
  params := []
  ret := .Unit
  locals := [arr,us,us,decl (.Int .I64),slice]
  requires := []
  ensures := []
  traitContract := none
  decreases := []
  effects := []
  body := some []
  intrinsic := none
  mayDiverge := false
  span := loc
}

private def bytes : Host.Bytes := [0,12,42,255]
private def store (a b : Nat) : Full.Store := {
  locals := [encode bytes,number a .Usize,number b .Usize,number (-8) .I64,encode []]
  tickets := [Data.Ticket.mk 0 [] 1 4 a,Data.Ticket.mk 0 [] 2 4 b]
}
private def s := store 1 3
private def window : Schema.Arg := .Shared ⟨0,[.Range 1 2]⟩
private def shared : Schema.Arg := .Shared ⟨0,[]⟩
private def bufferArg : Schema.Arg := .Mut ⟨0,[]⟩
private def literal (x : String) (t : Schema.IntTy) : Schema.Arg := .Value (.Const (.Int x t))
private def copy : Schema.Arg := .Value (.Copy 3)

theorem accepted :
    [window,shared,bufferArg,.Shared ⟨4,[]⟩,.Mut ⟨4,[]⟩,copy].mapM (readArg p f s) =
    some [.shared [12,42],.shared bytes,.buffer 0 bytes,.shared [],.buffer 4 [],.scalar .I64 (-8)] := by
  decide +kernel

theorem literals :
    [Schema.Arg.Const 0,literal "255" .U8,literal "-128" .I8].mapM (readArg p f s) =
    some [.shared [255],.scalar .U8 255,.scalar .I8 (-128)] := by cbv

theorem boundaries :
    readArg p f (store 4 4) window = some (.shared []) ∧
    readArg p f (store 0 4) window = some (.shared bytes) := by decide +kernel

private def without (k : Nat) := {s with tickets := s.tickets.eraseIdx k}
private def change (k : Nat) (v : Full.Value) := {s with locals := s.locals.set k v}
private def ghost (k : Nat) := {f with locals := f.locals.modify k fun d => {d with ghost := true}}

theorem badRanges :
    [without 0,without 1,store 3 1,store 1 5,change 1 (number (-1) .Usize),
     change 1 (number 1 .U64),change 1 (number 2 .Usize),change 2 (number 2 .Usize),
     {s with tickets := [Data.Ticket.mk 0 [] 1 3 1,Data.Ticket.mk 0 [] 2 4 3]},
     {s with tickets := [Data.Ticket.mk 0 [0] 1 4 1,Data.Ticket.mk 0 [] 2 4 3]},
     {s with tickets := [Data.Ticket.mk 0 [] 1 4 1,Data.Ticket.mk 4 [] 2 4 3]}].all
      (fun bad => (readArg p f bad window).isNone) = true := by decide +kernel

theorem badSources :
    [(ghost 0,s,bufferArg),(ghost 1,s,window),(ghost 2,s,window),(ghost 3,s,copy),
     (f,change 0 (encode [1,2,3]),shared),(f,change 0 (encode [1,2,3]),bufferArg),
     (f,change 3 (number (2^63) .I64),copy),(f,change 3 (number 4 .U64),copy),
     (f,change 3 empty,copy),
     (f,change 4 (.node .array [number 256 .U8]),.Shared ⟨4,[]⟩),
     (f,change 4 (.node .array [number (-1) .U8]),.Mut ⟨4,[]⟩),
     (f,change 4 (.node .array [number 42 .U16]),.Shared ⟨4,[]⟩),
     (f,change 4 (.node .array [empty]),.Mut ⟨4,[]⟩),
     ({f with locals := f.locals.set 0 (decl (.Slice (.Int .U16)))},s,shared)].all
       (fun (d,t,a) => (readArg p d t a).isNone) = true := by decide +kernel

theorem badArgs :
    [Schema.Arg.Const 2,.Value (.Move 3),.Value (.Copy 7),.Value (.Const .Unit),
     .Mut ⟨0,[.Range 1 2]⟩,.Shared ⟨0,[.Index 1]⟩,.Shared ⟨0,[.Range 1 2,.Deref]⟩,.Scratch 4].all
       (fun a => (readArg p f s a).isNone) = true := by decide +kernel

theorem badLiterals :
    [Schema.Arg.Const 1,literal "-1" .U8,literal "256" .U8,literal "01" .U8,literal "-0" .I64,
     literal "1x" .U8,literal "128" .I8,literal "-129" .I8].all
       (fun a => (readArg p f s a).isNone) = true := by cbv

#print axioms literals
#print axioms badLiterals
#print axioms accepted
#print axioms boundaries
#print axioms badRanges
#print axioms badSources
#print axioms badArgs
end Makoto.S1.HostLive.OperandCases
