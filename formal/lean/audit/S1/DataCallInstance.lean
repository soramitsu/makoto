import DataCallSafe
import DataStaticInstance

/-! Programs with calls that meet the premises, and programs that need them. -/
namespace Makoto.S1.Raw.Full.Calls.Example
open Schema Static Full.Example Static.Example
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

def reason : Result → Option Fault
  | .success _ => none
  | .rejected why _ _ => some why

def answer? : Result → Option Value
  | .success out => some out.value
  | .rejected .. => none

/-- Stack shorthand for examples whose source does not read stdin. -/
structure NoInput where
  live : Act
  saved : List Act
  room : Nat

def NoInput.state (x : NoInput) : State := ⟨x.live,noInput,x.saved,x.room⟩

/-- Evaluate one effect or one check of a stack by the interpreter's equations. -/
macro "compute" : tactic => `(tactic|
  simp [elems,slices,view,give,partly,rowAt,cut,Row.value,Row.fill,Value.kind,Value.children,Kind.row,
    NoInput.state,Calls.boot,Calls.perform,Calls.branch,touched,taken,moved,claimed,named,inside,write,writable,signature,framed,reach,opOf,output,readTarget,call,lend,pass,steady,
    Full.take,seen,collect,restore,resume,result,Calls.answer,Calls.shape,Calls.finish,State.acts,Act.ids,Full.perform,
    prepare,init,slotKinds,params,viewsOf,mutsOf,loansOf,intact,guard,local',mutable,temp,owner,Full.branch,select,Full.compute,readOperand,readAll,constant,load,
    locate,resolve,get,assign,patch,dropAt,must,require,Store.replace,Store.nat,Store.inventory,Store.ids,
    Value.every,filled,Value.live,Value.owners,Kind.owns,boxed,number,bit,unit,empty,typed,fits,
    parts,Data.inRange,Data.bits,Data.signed,Bind.bind,Except.bind,pure,Except.pure,nothing])

section
variable {p : Program} {f : Func} {b : Budget} {c c' : Config Window} {s t : State} {a : Advice} {n : Nat} {m : Mark}
variable {fid : Nat} {args : List Value} {why : Fault} {w : Store} {v : Value}

theorem before (r : Result) (d : Change) : reason (r.before d) = reason r := by cases r <;> rfl
theorem before' (r : Result) (d : Change) : answer? (r.before d) = answer? r := by cases r <;> rfl

theorem reasonStart (begins : Begins p fid args b f c w) (n : Nat)
    (rest : reason (drive machine engine p f b n c (boot f fid w b)) = some why) :
    reason (enter p fid args b n) = some why := by rw [starts begins,rest]

theorem answerStart (begins : Begins p fid args b f c w) (n : Nat)
    (rest : answer? (drive machine engine p f b n c (boot f fid w b)) = some v) :
    answer? (enter p fid args b n) = some v := by rw [starts begins,rest]

/-- One step of a run whose effect and next configuration are known. -/
theorem turn (t : NoInput) (a : Advice) (c' : Config Window) (room : spent machine b c = false)
    (eff : effectAt machine engine p f s c.live.stack = .ok ⟨t.state,a,none⟩) (ok : Calls.shape p t.state = true)
    (go : step machine p b a c = ⟨m,.running,c'⟩) :
    drive machine engine p f b (n+1) c s = (drive machine engine p f b n c' t.state).before ⟨t.state,a,none⟩ := by
  have ok : engine.shape p f t.state = true := ok
  simp [drive,room,eff,ok,go]

theorem last (t : NoInput) (a : Advice) (room : spent machine b c = false)
    (eff : effectAt machine engine p f s c.live.stack = .ok ⟨t.state,a,some v⟩) (ok : Calls.shape p t.state = true)
    (done : (step machine p b a c).status = .returned) (whole : Calls.finish p t.state v = true) :
    answer? (drive machine engine p f b (n+1) c s) = some v := by
  have ok : engine.shape p f t.state = true := ok
  have whole : engine.finish p f t.state v = true := whole
  simp [drive,room,eff,ok,done,whole,answer?]

theorem halts (room : spent machine b c = false)
    (eff : effectAt machine engine p f s c.live.stack = .error why) :
    reason (drive machine engine p f b (n+1) c s) = some why := by
  simp [drive,room,eff,reason]

end

/-! A function that calls itself while its flag is set. The box travels down
    with every call, and comes back with every return. -/

def deepCode : Block := [
  at' 1 (.If (.Copy 0) [at' 2 (.Call (some 2) (.Fn 0) [.Value (.Copy 0),.Value (.Move 1)] []),at' 3 (.Return (some (.Move 2)))] []),
  at' 4 (.Return (some (.Move 1)))]
def deepFn : Func := body [⟨0,.Value⟩,⟨1,.Value⟩] owner [local' "go" .Bool,local' "b" owner,temp 0 owner] deepCode
def deep : Program := single [] deepFn

theorem deepAccepted : Calls.accepts values deep = true := by decide

theorem deepAdmits (go x : Bool) (a : Nat) : Admissible deep deepFn [bit go,boxed a (bit x)] := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro i v d here decl
    match i with
    | 0 => simp only [List.getElem?_cons_zero,Option.some.injEq] at here; subst here; cases decl; cases go <;> rfl
    | 1 =>
      simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at here
      subst here; cases decl; cases x <;> rfl
    | i+2 => simp at here
  · simp [Value.every,filled,boxed,bit]
  · simp [Value.owners,Kind.owns,boxed,bit]

/-- The premises hold for a recursive program that owns a box. -/
theorem deepRuns (go x : Bool) (a : Nat) (budget : Budget) (n : Nat) :
    (∃ out, enter deep 0 [bit go,boxed a (bit x)] budget n = .success out) ∨
    ∃ why i ticks, enter deep 0 [bit go,boxed a (bit x)] budget n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit] :=
  outcome valuesLend deepAccepted rfl rfl (deepAdmits go x a) fun _ _ _ => noDuty

/-- With the flag set, the first call uses the last level of a depth of two,
    and the second one stops at the limit. -/
theorem deepStops (a : Nat) (x : Bool) : reason (enter deep 0 [bit true,boxed a (bit x)] ⟨40,2⟩ 40) = some .limit := by
  let s : Store := ⟨[bit true,boxed a (bit x),empty],[],[]⟩
  have first : prepare deep deepFn [bit true,boxed a (bit x)] = some s := by
    simp only [deepFn,body,s]; cases x <;> compute
  refine reasonStart (f := deepFn) ⟨by decide,rfl,rfl,rfl,first⟩ 40 ?_
  let up : Act := ⟨0,⟨[bit true,empty,empty],[],[]⟩,[],[],none⟩
  rw [turn ⟨⟨0,s,[],[],none⟩,[],1⟩ {condition := true} _ (by decide) (by
      refine Eq.trans (b := Calls.branch (boot deepFn 0 s ⟨40,2⟩) (.Copy 0)) rfl ?_; simp only [s,deepFn,body]; compute) (by simp only [deep,single,deepFn,body,s]; cases x <;> compute) rfl,
    before,turn ⟨⟨0,s,[],[],some 2⟩,[up],0⟩ {} _ (by decide) (by
      show Calls.perform deep _ (.Call ..) = _; simp only [deep,single,deepFn,body,s,up]; compute)
      (by simp only [deep,single,deepFn,body,s,up]; cases x <;> compute) rfl,
    before,turn ⟨⟨0,s,[],[],some 2⟩,[up],0⟩ {condition := true} _ (by decide) (by
      refine Eq.trans (b := Calls.branch ⟨⟨0,s,[],[],some 2⟩,noInput,[up],0⟩ (.Copy 0)) rfl ?_; simp only [s]; compute)
      (by simp only [deep,single,deepFn,body,s,up]; cases x <;> compute) rfl,before]
  exact halts (by decide) (by show Calls.perform deep _ (.Call ..) = _; simp only [deep,single,deepFn,body,s,up]; compute)

/-! A box goes through another function and comes back. -/

def several (fns : List Func) : Program := ⟨"calls",[],[],[],[],[],fns,[],none⟩
def echoFn : Func := body [⟨0,.Value⟩] owner [local' "b" owner] [at' 1 (.Return (some (.Move 0)))]
def relayCode : Block := [at' 1 (.Call (some 1) (.Fn 1) [.Value (.Move 0)] []),at' 2 (.Return (some (.Move 1)))]
def relayFn : Func := body [⟨0,.Value⟩] owner [local' "b" owner,temp 0 owner] relayCode
def relay : Program := several [relayFn,echoFn]

theorem relayAccepted : Calls.accepts values relay = true := by decide

theorem relayReturns (a : Nat) (x : Bool) :
    answer? (enter relay 0 [boxed a (bit x)] ⟨40,2⟩ 40) = some (boxed a (bit x)) := by
  let v := boxed a (bit x)
  have first : prepare relay relayFn [boxed a (bit x)] = some ⟨[v,empty],[],[]⟩ := by
    simp only [relayFn,body,v]; cases x <;> compute
  refine answerStart (f := relayFn) ⟨by decide,rfl,rfl,rfl,first⟩ 40 ?_
  rw [turn ⟨⟨1,⟨[v],[],[]⟩,[],[],some 1⟩,[⟨0,⟨[empty,empty],[],[]⟩,[],[],none⟩],0⟩ {} _ (by decide) (by
      show Calls.perform relay _ (.Call ..) = _; simp only [relay,several,relayFn,echoFn,body,v]; compute)
      (by simp only [relay,several,relayFn,echoFn,body,v]; cases x <;> compute) rfl,
    before',turn ⟨⟨0,⟨[empty,v],[],[]⟩,[],[],none⟩,[],1⟩ {} _ (by decide) (by
      show Calls.perform relay _ (.Return ..) = _; simp only [relay,several,relayFn,echoFn,body,v]; cases x <;> compute)
      (by simp only [relay,several,relayFn,echoFn,body,v]; cases x <;> compute) rfl,before']
  exact last ⟨⟨0,⟨[empty,empty],[],[]⟩,[],[],none⟩,[],1⟩ {} (by decide) (by
      show Calls.perform relay _ (.Return ..) = _; simp only [relay,several,relayFn,echoFn,body,v]; cases x <;> compute)
    (by simp only [relay,several,relayFn,echoFn,body]; compute) rfl
    (by simp only [relay,several,relayFn,echoFn,body]; cases x <;> compute)

/-! Without acceptance the conclusion fails. -/

/-- One box for two parameters. -/
def pairFn : Func := body [⟨0,.Value⟩,⟨1,.Value⟩] .Unit [local' "a" owner,local' "b" owner]
  [at' 1 (.Drop ⟨0,[]⟩),at' 2 (.Drop ⟨1,[]⟩),at' 3 (.Return none)]
def doubleCode : Block := [at' 1 (.Call none (.Fn 1) [.Value (.Move 0),.Value (.Move 0)] []),at' 2 (.Return none)]
def doubleFn : Func := body [⟨0,.Value⟩] .Unit [local' "b" owner] doubleCode
def double : Program := several [doubleFn,pairFn]

theorem doubleRefused : Calls.accepts values double = false := by decide

theorem doubleInvalid (a : Nat) (x : Bool) : reason (enter double 0 [boxed a (bit x)] ⟨40,2⟩ 40) = some .invalid := by
  have first : prepare double doubleFn [boxed a (bit x)] = some ⟨[boxed a (bit x)],[],[]⟩ := by
    simp only [doubleFn,body]; cases x <;> compute
  refine reasonStart (f := doubleFn) ⟨by decide,rfl,rfl,rfl,first⟩ 40 ?_
  exact halts (by decide) (by
    show Calls.perform double _ (.Call ..) = _; simp only [double,several,doubleFn,pairFn,body]; compute)

/-- The callee returns while it still owns its argument. -/
def keepFn : Func := body [⟨0,.Value⟩] .Unit [local' "b" owner] [at' 1 (.Return none)]
def lossCode : Block := [at' 1 (.Call none (.Fn 1) [.Value (.Move 0)] []),at' 2 (.Return none)]
def lossFn : Func := body [⟨0,.Value⟩] .Unit [local' "b" owner] lossCode
def loss : Program := several [lossFn,keepFn]

theorem lossRefused : Calls.accepts values loss = false := by decide

theorem lossInvalid (a : Nat) (x : Bool) : reason (enter loss 0 [boxed a (bit x)] ⟨40,2⟩ 40) = some .invalid := by
  let v := boxed a (bit x)
  have first : prepare loss lossFn [boxed a (bit x)] = some ⟨[v],[],[]⟩ := by
    simp only [lossFn,body,v]; cases x <;> compute
  refine reasonStart (f := lossFn) ⟨by decide,rfl,rfl,rfl,first⟩ 40 ?_
  rw [turn ⟨⟨1,⟨[v],[],[]⟩,[],[],none⟩,[⟨0,⟨[empty],[],[]⟩,[],[],none⟩],0⟩ {} _ (by decide) (by
      show Calls.perform loss _ (.Call ..) = _; simp only [loss,several,lossFn,keepFn,body,v]; compute)
      (by simp only [loss,several,lossFn,keepFn,body,v]; cases x <;> compute) rfl,before]
  exact halts (by decide) (by
    show Calls.perform loss _ (.Return ..) = _; simp only [loss,several,lossFn,keepFn,body,v]; compute)

/-! Console calls read the declared value and leave it available for a
    subsequent return. The literal form admits bytes only in print_str. -/
def booleanPrint : Func :=
  {body [⟨0,.Value⟩] .Unit [local' "x" .Bool] [] with
    name := ⟨"@builtin","print_bool"⟩, effects := [.Io], body := none, intrinsic := some .PrintBool}

def writing (g : Func) (a : Arg) : Program :=
  several [{body [⟨0,.Value⟩] .Bool [local' "x" .Bool]
    [at' 0 (.Call none (.Fn 1) [a] []), at' 1 (.Return (some (.Copy 0)))] with effects := [.Io]},g]

theorem writesCopy : Calls.accepts values (writing booleanPrint (.Value (.Copy 0))) = true := by decide

theorem observesBoolean (b : Bool) :
    (printSite (writing booleanPrint (.Value (.Copy 0))) none 1 [.Value (.Copy 0)] []).bind
      (Output.event ⟨[bit b],[],[]⟩) = some (.inr (.Bool,bit b)) := by
  change (Output.scalar .Bool 0).event ⟨[bit b],[],[]⟩ = _
  simp [Output.event,load,locate,resolve,get,Value.live,Value.every,filled,bit,guard]

theorem wrongPrint :
    Calls.accepts values (writing booleanPrint (.Value (.Move 0))) = false ∧
    Calls.accepts values (writing booleanPrint (.Value (.Copy 1))) = false ∧
    Calls.accepts values (writing {booleanPrint with effects := []} (.Value (.Copy 0))) = false ∧
    Calls.accepts values (writing {booleanPrint with intrinsic := some .PrintUint} (.Value (.Copy 0))) = false ∧
    Calls.accepts values (writing {booleanPrint with name := ⟨"user","print_bool"⟩} (.Value (.Copy 0))) = false ∧
    (output booleanPrint (some 1) [.Value (.Copy 0)] []).isNone = true ∧
    (output booleanPrint none [.Value (.Const (.Bytes [65]))] []).isNone = true := by decide

def textPrint : Func :=
  {booleanPrint with name := ⟨"@builtin","print_str"⟩, params := [], locals := [], intrinsic := some .PrintStr}

theorem observesText :
    (output textPrint none [.Value (.Const (.Bytes [0,255]))] []).bind
      (Output.event ⟨[],[],[]⟩) = some (.inl [0,255]) ∧
    (output textPrint none [.Value (.Const (.Bytes [256]))] []).isNone = true ∧
    (output textPrint none [] []).isNone = true ∧
    (output {textPrint with name := ⟨"@builtin","println"⟩,intrinsic := some .Println} none [] []).bind
      (Output.event ⟨[],[],[]⟩) = some (.inl [10]) := by decide

/-! A single read followed by a return. The next observation may differ from
    the first, and even EOF is an explicit response supplied by the oracle. -/
def readByte : Func :=
  {textPrint with name := ⟨"@builtin","read_byte"⟩, intrinsic := some .ReadByte, ret := byteType, span := ⟨4294967295,0,0⟩}

def readFn : Func :=
  {body [] byteType [temp 0 byteType]
    [at' 0 (.Call (some 0) (.Fn 1) [] []), at' 1 (.Return (some (.Copy 0)))] with effects := [.Io]}

def reader := several [readFn,readByte]

theorem readAdmitted : Calls.accepts values reader = true := by decide

theorem badReader :
    Calls.accepts values (several [{readFn with effects := []},readByte]) = false ∧
    Calls.accepts values (several [{readFn with locals := [temp 0 (.Int .U8)]},readByte]) = false ∧
    Calls.accepts values (several [readFn,{readByte with effects := []}]) = false ∧
    Calls.accepts values (several [readFn,{readByte with intrinsic := some .Println}]) = false ∧
    readSite reader none 1 [] [] = false ∧
    readSite reader (some 0) 1 [.Value (.Copy 0)] [] = false := by decide

theorem arbitraryRead (input : Oracle) :
    let m : State := ⟨⟨0,⟨[empty],[],[]⟩,[],[],none⟩,input,[],0⟩
    Calls.perform reader m (.Call (some 0) (.Fn 1) [] []) =
      .ok {data := ⟨⟨0,⟨[byteValue (input 0)],[],[]⟩,[],[],none⟩,nextInput input,[],0⟩} := by
  dsimp only
  change receive _ (some 0) = _
  cases e : input 0 with
  | none => simp only [receive,e,byteValue]; compute
  | some b => simp only [receive,e,byteValue]; compute

#print axioms arbitraryRead
#print axioms deepRuns
#print axioms deepStops
#print axioms relayReturns
#print axioms doubleInvalid
#print axioms lossInvalid
end Makoto.S1.Raw.Full.Calls.Example
