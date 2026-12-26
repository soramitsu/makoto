import DataStaticRun
import DataFullInstance

/-! Programs that meet the premises, and programs that need them. -/
namespace Makoto.S1.Raw.Full.Static.Example
open Schema Full.Example
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

/-! The parcel of `DataFullInstance`, for every pair of boxes. -/

theorem parcelAccepted : Static.accepts program = true := by decide

theorem parcelAdmits (a b : Nat) (x y : Bool) (ne : a ≠ b) : Admissible program fn [two a b x y] := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro i v d here decl
    match i,here with
    | 0,here => cases here; cases decl; cases x <;> cases y <;> rfl
    | i+1,here => simp at here
  · simp [two,Value.every,filled,boxed,bit]
  · simp [two,Value.owners,Kind.owns,boxed,bit,ne]

/-- The premises of the theorem hold for a program that owns boxes. -/
theorem parcelRuns (a b : Nat) (x y : Bool) (ne : a ≠ b) (budget : Budget) (n : Nat) :
    (∃ out, enter program 0 [two a b x y] budget n = .success out) ∨
    ∃ why i ticks, enter program 0 [two a b x y] budget n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit] :=
  outcome parcelAccepted rfl rfl (parcelAdmits a b x y ne)

def body (params : List Param) (ret : Ty) (locals : List LocalDecl) (code : Block) : Func :=
  ⟨⟨"main","run"⟩,true,false,false,false,[],params,ret,locals,[],[],none,[],[],some code,none,false,span⟩
def single (types : List TypeDef) (f : Func) : Program := ⟨"static",[],types,[],[],[],[f],[],none⟩

def mutable (name : String) (t : Ty) : LocalDecl := {local' name t with isMutable := true}
def temp (n : Nat) (t : Ty) : LocalDecl := ⟨.Temp n,t,false,false,span⟩
def at' (n : Nat) (k : StmtKind) : Stmt := ⟨k,n,span⟩

def reason : Result → Option Fault
  | .success _ => none
  | .rejected why _ _ => some why

def budget' : Budget := ⟨40,1⟩

theorem nothing {α : Type} : (failure : Option α) = none := rfl

/-- Evaluate one effect or one check of a store by the interpreter's equations. -/
macro "evaluate" : tactic => `(tactic|
  simp [Full.take,partly,rowAt,cut,Row.value,Row.fill,Value.kind,Value.children,Kind.row,records,checked,
    init,slotKinds,guard,local',mutable,temp,owner,perform,branch,select,compute,readOperand,readAll,constant,load,
    locate,resolve,get,assign,patch,dropAt,must,require,Store.replace,Store.nat,Store.inventory,Store.ids,
    Value.every,filled,Value.owners,Kind.owns,boxed,number,bit,unit,empty,typed,fits,finish,pick,Full.accepts,
    parts,lost,bindAll,tagOf,Data.inRange,Data.bits,Data.signed,Bind.bind,Except.bind,pure,Except.pure,nothing])

section
variable {p : Program} {f : Func} {b : Budget} {c c' : Config Window} {s t : Store} {a : Advice} {n : Nat} {m : Mark}
variable {fid : Nat} {args : List Value} {why : Fault}

theorem before (r : Result) (d : Change) : reason (r.before d) = reason r := by cases r <;> rfl

theorem reasonStart (begins : Begins p fid args b f c s) (n : Nat) (rest : reason (drive machine engine p f b n c s) = some why) :
    reason (enter p fid args b n) = some why := by rw [starts begins,rest]

/-- One step of a run whose effect and next configuration are known. -/
theorem turn (t : Store) (a : Advice) (c' : Config Window) (room : spent machine b c = false)
    (eff : effectAt machine engine p f s c.live.stack = .ok ⟨t,a,none⟩) (shape : typed p f t = true)
    (go : step machine p b a c = ⟨m,.running,c'⟩) (rest : reason (drive machine engine p f b n c' t) = some why) :
    reason (drive machine engine p f b (n+1) c s) = some why := by
  have shape : engine.shape p f t = true := shape
  simp [drive,room,eff,shape,go,before,rest]

theorem halts (room : spent machine b c = false)
    (eff : effectAt machine engine p f s c.live.stack = .error why) :
    reason (drive machine engine p f b (n+1) c s) = some why := by
  simp [drive,room,eff,reason]

end

/-! A loop that empties a field and fills it again. The field is missing in
    the middle of each round and present at the loop head. -/

def slot : TypeDef := .Struct ⟨⟨"main","Slot"⟩,[⟨"box",.Option owner⟩,⟨"n",.Bool⟩],false,false,none,span⟩
def field : Place := ⟨2,[.Field 0]⟩

def refill : Block := [at' 4 (.Drop field),at' 5 (.Let 3 .None),at' 6 (.Assign field (.Move 3)),
  at' 7 (.Assign ⟨4,[]⟩ (.Const (.Bool false)))]

def drainCode : Block := [at' 1 (.Let 2 (.Use (.Move 0))),at' 2 (.Let 4 (.Use (.Copy 1))),
  at' 3 (.While [] (.Copy 4) [] [] refill false),at' 8 (.Return (some (.Move 2)))]

def drainFn : Func := body [⟨0,.Value⟩,⟨1,.Value⟩] (.Struct 0)
  [local' "p" (.Struct 0),local' "go" .Bool,mutable "q" (.Struct 0),local' "t" (.Option owner),mutable "more" .Bool]
  drainCode
def drain : Program := single [slot] drainFn

def holding (a : Nat) (x n : Bool) : Value := .node (.record 0) [.node .some [boxed a (bit x)],bit n]

/-- The state at the loop head, and inside the loop while the field is gone. -/
def around : St := ⟨[false,true,true,false,true],[false,true,true,false,true],[],[],[]⟩
def missing (t : Bool) : St := ⟨[false,true,true,t,true],[false,true,true,t,true],[(field,true)],[],[]⟩

theorem next {p : Program} {f : Func} {x : Stmt} {xs : Block} {st u : St} {o : Out}
    (one : stmt p f x st = some ⟨some u,[]⟩) (rest : block p f xs u = some o) :
    block p f (x::xs) st = some o := by
  simp only [block,one,rest,Option.bind_eq_bind,Option.bind_some,List.nil_append]; rfl

theorem refillFlows : block drain drainFn refill around = some ⟨some around,[]⟩ :=
  next (u := missing false) rfl (next (u := missing true) rfl (next (u := around) rfl (next (u := around) rfl rfl)))

theorem loopFlows : stmt drain drainFn (at' 3 (.While [] (.Copy 4) [] [] refill false)) around =
    some ⟨some around,[]⟩ := by
  have pass : round drain drainFn (block drain drainFn []) (.Copy 4) (block drain drainFn refill) around =
      some ⟨[around],[around],[]⟩ := by
    simp only [round]; rfl
  simp only [at',stmt,action,patience,settle,pass]
  rfl

theorem drainFlows : block drain drainFn drainCode (begin drainFn) = some ⟨none,[]⟩ :=
  next (u := ⟨[false,true,true,false,false],[false,true,true,false,false],[],[],[]⟩) rfl
    (next (u := around) rfl (next loopFlows rfl))

theorem drainAccepted : Static.accepts drain = true := by
  have fits : (function drain drainFn) = true := by
    simp only [function,show drainFn.body = some drainCode from rfl,drainFlows]; decide
  show ((drainFn.body.isNone || function drain drainFn) && true) = true
  rw [fits]; rfl

theorem drainAdmits (a : Nat) (x n go : Bool) :
    Admissible drain drainFn [holding a x n,bit go] := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro i v d here decl
    match i with
    | 0 =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at here
      subst here
      simp only [drainFn,body,List.getElem?_cons_zero,Option.some.injEq] at decl
      subst decl
      simp [drain,single,holding,slot,fits,local',owner,boxed,bit]
    | 1 =>
      simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at here
      subst here
      simp only [drainFn,body,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at decl
      subst decl
      simp [fits,local',bit]
    | i+2 => simp at here
  · simp [holding,Value.every,filled,boxed,bit]
  · simp [holding,Value.owners,Kind.owns,boxed,bit]

theorem drainRuns (a : Nat) (x n go : Bool) (budget : Budget) (fuel : Nat) :
    (∃ out, enter drain 0 [holding a x n,bit go] budget fuel = .success out) ∨
    ∃ why i ticks, enter drain 0 [holding a x n,bit go] budget fuel = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit] :=
  outcome drainAccepted rfl rfl (drainAdmits a x n go)

/-! An accepted program may stop with a language fault. -/

theorem shiftAccepted : Static.accepts shiftProgram = true := by decide
theorem shiftFaults : ∃ i ticks, enter shiftProgram 0 [number 1 .I8,number 8 .U32] budget 40 =
    .rejected .shift i ticks := by
  rcases allShifts 1 8 (by decide) (by decide) with ⟨_,h⟩ | ⟨h,_⟩ | ⟨h,_⟩
  · exact ⟨_,_,h⟩
  · contradiction
  · contradiction

/-! Without acceptance the conclusion fails. Each program below is refused
    and has a run that stops with `invalid`. -/

/-- A box is lost at the return. -/
def leakCode : Block := [at' 1 (.Return none)]
def leakFn : Func := body [⟨0,.Value⟩] .Unit [local' "p" owner] leakCode
def leak : Program := single [] leakFn

theorem leakRefused : Static.accepts leak = false := by decide

theorem leakInvalid (a : Nat) (x : Bool) : reason (enter leak 0 [boxed a (bit x)] budget 40) = some .invalid := by
  have first : init leak leakFn [boxed a (bit x)] = some ⟨[boxed a (bit x)],[],[]⟩ := by
    simp only [leakFn,body]; cases x <;> evaluate
  refine reasonStart ⟨by decide,rfl,rfl,rfl,first⟩ 40 ?_
  have eff : effectAt machine engine leak leakFn ⟨[boxed a (bit x)],[],[]⟩
      [.block ⟨leakCode,0⟩] = .ok ⟨⟨[boxed a (bit x)],[],[]⟩,{},some unit⟩ := rfl
  have room : spent machine budget (cursor leakCode 0 0 []) = false := by decide
  have open' : finish leak leakFn ⟨[boxed a (bit x)],[],[]⟩ unit = false := by
    simp only [leakFn,body]; evaluate
  have done : (step machine leak budget {} (cursor leakCode 0 0 [])).status = .returned := rfl
  show reason (drive machine engine leak _ budget 40 (cursor leakCode 0 0 []) _) = _
  rw [drive]
  simp only [cursor] at room done
  simp only [cursor,room,eff,done,Bool.false_eq_true,if_false]
  split
  · simp only [engine] at open' ⊢
    simp [open',reason]
  · rfl

/-- A box is dropped on one side of a branch, then again after the join. -/
def once : Block := [at' 2 (.Drop ⟨0,[]⟩)]
def twiceCode : Block := [at' 1 (.If (.Copy 1) once []),at' 3 (.Drop ⟨0,[]⟩),at' 4 (.Return none)]
def twiceFn : Func := body [⟨0,.Value⟩,⟨1,.Value⟩] .Unit [local' "p" owner,local' "c" .Bool] twiceCode
def twice : Program := single [] twiceFn

theorem twiceRefused : Static.accepts twice = false := by decide

theorem twiceInvalid (a : Nat) (x : Bool) :
    reason (enter twice 0 [boxed a (bit x),bit true] budget 40) = some .invalid := by
  have first : init twice twiceFn [boxed a (bit x),bit true] =
      some ⟨[boxed a (bit x),bit true],[],[]⟩ := by
    simp only [twiceFn,body]; cases x <;> evaluate
  refine reasonStart ⟨by decide,rfl,rfl,rfl,first⟩ 40 ?_
  let k : Spine Window := [.block ⟨twiceCode,1⟩]
  refine turn ⟨[boxed a (bit x),bit true],[],[]⟩ {condition := true} (cursor once 0 1 k) (by decide)
    (by show branch _ _ = _; evaluate) (by simp only [twiceFn,body]; cases x <;> evaluate) rfl ?_
  refine turn ⟨[empty,bit true],[a],[]⟩ {} (cursor once 1 2 k) (by decide)
    (by show perform twiceFn _ (.Drop ⟨0,[]⟩) = _; evaluate) (by simp only [twiceFn,body]; evaluate) rfl ?_
  refine turn ⟨[empty,bit true],[a],[]⟩ {} (cursor twiceCode 1 2 []) (by decide) rfl
    (by simp only [twiceFn,body]; evaluate) rfl ?_
  exact halts (by decide) (by show perform twiceFn _ (.Drop ⟨0,[]⟩) = _; evaluate)

/-- Two checked indices of one array. A variant check at the first does not
    survive a write at the second, because both may name the same element. -/
def aliasCode : Block := [at' 1 (.Let 3 (.Use (.Copy 0))),at' 2 (.BoundsCheck 4 (.Copy 1) ⟨3,[]⟩),
  at' 3 (.BoundsCheck 5 (.Copy 2) ⟨3,[]⟩),at' 4 (.VariantCheck ⟨3,[.Index 4]⟩ 1),
  at' 5 (.Let 6 .None),at' 6 (.Assign ⟨3,[.Index 5]⟩ (.Copy 6)),
  at' 7 (.Let 7 (.Load ⟨3,[.Index 4,.Variant 1,.Field 0]⟩)),at' 8 (.Return (some (.Copy 7)))]
def aliasFn : Func := body [⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Value⟩] .Bool
  [local' "a" (.Array (.Option .Bool) 2),local' "i" (.Int .Usize),local' "j" (.Int .Usize),
    mutable "l" (.Array (.Option .Bool) 2),temp 0 (.Int .Usize),temp 1 (.Int .Usize),
    local' "none" (.Option .Bool),local' "r" .Bool] aliasCode
def alias : Program := single [] aliasFn

def one : Value := number 1 .Usize
def somes (x y : Value) : Value := .node .array [x,y]
def full' : Value := .node .some [bit true]
def none' : Value := .node .none []

theorem aliasRefused : Static.accepts alias = false := by decide

theorem aliasInvalid : reason (enter alias 0 [somes full' full',one,one] budget' 40) = some .invalid := by
  let v := somes full' full'
  have first : init alias aliasFn [somes full' full',one,one] =
      some ⟨[v,one,one,empty,empty,empty,empty,empty],[],[]⟩ := by
    simp only [aliasFn,body,v,somes,full',one]; evaluate
  refine reasonStart ⟨by decide,rfl,rfl,rfl,first⟩ 40 ?_
  let t1 : Data.Ticket := ⟨3,[],4,2,1⟩
  let t2 : Data.Ticket := ⟨3,[],5,2,1⟩
  refine turn ⟨[v,one,one,v,empty,empty,empty,empty],[],[]⟩ {} (cursor aliasCode 1 1 []) (by decide)
    (by show perform aliasFn _ (.Let ..) = _; simp only [v,somes,full',one]; evaluate)
    (by simp only [aliasFn,body,v,somes,full',one]; evaluate) rfl ?_
  refine turn ⟨[v,one,one,v,one,empty,empty,empty],[],[t1]⟩ {} (cursor aliasCode 2 2 []) (by decide)
    (by show perform aliasFn _ (.BoundsCheck ..) = _; simp only [aliasFn,body,v,somes,full',one,t1]; evaluate)
    (by simp only [aliasFn,body,v,somes,full',one]; evaluate) rfl ?_
  refine turn ⟨[v,one,one,v,one,one,empty,empty],[],[t2,t1]⟩ {} (cursor aliasCode 3 3 []) (by decide)
    (by show perform aliasFn _ (.BoundsCheck ..) = _; simp only [aliasFn,body,v,somes,full',one,t1,t2]; evaluate)
    (by simp only [aliasFn,body,v,somes,full',one]; evaluate) rfl ?_
  refine turn ⟨[v,one,one,v,one,one,empty,empty],[],[t2,t1]⟩ {} (cursor aliasCode 4 4 []) (by decide)
    (by show perform aliasFn _ (.VariantCheck ..) = _; simp only [v,somes,full',one,t1,t2]; evaluate)
    (by simp only [aliasFn,body,v,somes,full',one]; evaluate) rfl ?_
  refine turn ⟨[v,one,one,v,one,one,none',empty],[],[t2,t1]⟩ {} (cursor aliasCode 5 5 []) (by decide)
    (by show perform aliasFn _ (.Let ..) = _; simp only [v,somes,full',one,t1,t2,none']; evaluate)
    (by simp only [aliasFn,body,v,somes,full',one,none']; evaluate) rfl ?_
  refine turn ⟨[v,one,one,somes full' none',one,one,none',empty],[],[t2,t1]⟩ {} (cursor aliasCode 6 6 []) (by decide)
    (by show perform aliasFn _ (.Assign ..) = _; simp only [aliasFn,body,v,somes,full',one,t1,t2,none']; evaluate)
    (by simp only [aliasFn,body,v,somes,full',one,none']; evaluate) rfl ?_
  exact halts (by decide) (by
    show perform aliasFn _ (.Let ..) = _; simp only [v,somes,full',one,t1,t2,none']; evaluate)

#print axioms parcelRuns
#print axioms drainRuns
#print axioms shiftFaults
#print axioms leakInvalid
#print axioms twiceInvalid
#print axioms aliasInvalid
end Makoto.S1.Raw.Full.Static.Example
