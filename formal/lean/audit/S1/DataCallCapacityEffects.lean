import DataCallCapacity

/-! Compute each source effect in the actual caller. In particular,
    information from the shared VecCapacity loan survives to the
    comparison that guards the exclusive VecPush loan. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Generic
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Capacity
open Exchange (span byte wordTy dst)

variable (a : Input) (b : Budget)

local macro "ordinaryEffect" : tactic => `(tactic |
  simp [state,boot,perform,touched,taken,moved,inside,Full.perform,Full.compute,require,must,
    readOperand,load,Full.locate,resolve,get,Value.live,Value.every,filled,Value.owners,Kind.owns,
    rowAt,cut,dst,Value.kind,Value.children,Kind.row,assign,patch,Store.replace,viewsOf,params,mutsOf,
    loansOf,Input.initial,Input.measured,Input.guarded,Input.queried,Input.frame,Input.vector,
    Input.room,size,number,entry,p,binary,bit,ordered,shifts,answer,Full.branch,
    Bind.bind,Except.bind,pure,Except.pure,guard])

theorem measure :
    effectAt machine engine p entry (state b a.initial) (cfg 0).live.stack =
      .ok {data := state b a.measured} := by
  change perform p _ (.Let 2 (.Len dst)) = _
  ordinaryEffect

theorem compare :
    effectAt machine engine p entry (state b a.queried) (cfg 2).live.stack =
      .ok {data := state b a.guarded} := by
  change perform p _ (.Let 4 (.Binary .Lt (.Copy 2) (.Copy 3))) = _
  ordinaryEffect

theorem test :
    effectAt machine engine p entry (state b a.guarded) (cfg 3).live.stack =
      .ok {data := state b a.guarded,advice := {condition := a.room}} := by
  change perform p _ (.If (.Copy 4) add keep) = _
  ordinaryEffect

theorem finish :
    perform p (state b a.final) (.Return (some (.Copy 4))) =
      .ok {data := state b a.final,result := some (bit a.room)} := by
  unfold Input.final
  ordinaryEffect

theorem vector (s : Store) (first : s.locals[0]? = some (a.vector a.xs)) :
    Full.view s dst false = some (a.vector a.xs) := by
  simp [Full.view,partly,cut,dst,load,Full.locate,first,resolve,get,a.vectorLive,guard]

theorem checkedRoom : Push.room a.guarded dst = some a.room := by
  have v := vector a a.guarded rfl
  rw [Push.capacity v]
  simp [Input.room]

theorem queried :
    effectAt machine engine p entry (state b a.measured) (cfg 1).live.stack =
      .ok {data := state b a.queried} := by
  change serve p (state b a.measured) .VecCapacity readCap (some 3) 0 [.Shared dst] [] = _
  have frame : framed readCap = true := by decide
  have formals : readCap.params = [⟨0,.Ref⟩] := rfl
  have slice : elems p readCap 0 = false := rfl
  have count : readCap.locals.length = 1 := rfl
  have fn : p.fns[0]? = some readCap := rfl
  have ty : readCap.ret = wordTy := rfl
  have same := vector a a.measured rfl
  have acted : operate .VecCapacity [a.vector a.xs] = some ([a.vector a.xs],[],size a.cap) := rfl
  simp [serve,frame,formals,slice,count,fn,ty,lend,pass,state,boot,same,acted,steady,
    answer,collect,seen,resume,restore,result,viewsOf,params,mutsOf,loansOf,entry,require,must,
    Bind.bind,Except.bind,pure,Except.pure,guard]
  simp [size,number,wordTy,fits,inputSize a.small,Input.measured,Input.queried,Input.frame,
    assign,Full.locate,get,resolve,patch,Value.live,Value.every,Value.owners,Kind.owns,filled,guard,Store.replace]

def lent (a : Input) : Store := {a.guarded with locals := a.guarded.locals.set 0 empty}

theorem lendVector :
    lend p (elems p push) a.guarded 0 push.params args =
      some ([a.vector a.xs,octet a.x],[],[(0,some dst)],lent a) := by
  have formals : push.params = [⟨0,.RefMut⟩,⟨1,.Value⟩] := rfl
  have slice : elems p push 0 = false := rfl
  have live : (octet a.x).live = true := by simp [octet,number,Value.live,Value.every,filled]
  have clear : (octet a.x).owners = [] := by simp [octet,number,Value.owners,Kind.owns]
  simp [lend,formals,args,pass,slice,Full.take,readOperand,partly,cut,dst,load,Full.locate,
    Input.guarded,Input.frame,resolve,get,patch,a.vectorLive,live,clear,guard,Store.replace,lent]

theorem applied (yes : a.room = true) :
    operate .VecPush [a.vector a.xs,octet a.x] =
      some ([a.vector a.result,empty],[],unit) := by
  have acted := Push.append (vector a a.guarded rfl) (octet a.x) ((checkedRoom a).trans (congrArg some yes))
  simpa [Input.result,yes,Input.vector] using acted

theorem restored : give (lent a) dst (a.vector a.result) = some a.final := by
  simp [give,rowAt,lent,dst,Input.guarded,Input.frame,Input.final,cut,Full.locate,resolve,get,
    assign,guard,Value.kind,Kind.row,patch,a.vectorLive,Value.owners,Kind.owns,Store.replace,
    show (failure : Option Unit) = none by rfl]

theorem collected :
    collect [] [(0,some dst)] {locals := [a.vector a.result,empty]} =
      some ([(some dst,a.vector a.result)],{locals := [empty,empty]}) := by
  simp [collect,Full.take,partly,Full.locate,cut,resolve,get,patch,Store.replace,guard,a.vectorLive]

theorem pushed (yes : a.room = true) :
    effectAt machine engine p entry (state b a.guarded) (arm true 0).live.stack =
      .ok {data := state b a.final} := by
  change serve p (state b a.guarded) .VecPush push none 1 args [] = _
  have frame : framed push = true := by decide
  have count : push.locals.length = 2 := rfl
  have fn : p.fns[1]? = some push := rfl
  have ty : push.ret = Ty.Unit := rfl
  simp [serve,frame,count,fn,ty,state,boot,lendVector,applied a yes,steady,
    answer,collected,seen,resume,restore,result,viewsOf,params,mutsOf,loansOf,entry,require,must,
    restored,unit,Value.live,Value.every,filled,Value.owners,Kind.owns,fits,
    Bind.bind,Except.bind,pure,Except.pure,guard]

theorem unchanged (no : a.room = false) :
    a.xs.length = a.cap ∧ a.final = a.guarded := by
  have len := a.bound
  have full := no
  simp only [Input.room,decide_eq_false_iff_not] at full
  exact ⟨by omega,by simp [Input.final,Input.guarded,Input.result,no]⟩

theorem returned (yes : a.room = true) :
    a.xs.length < a.cap ∧ a.result = a.xs ++ [a.x] :=
  ⟨of_decide_eq_true yes,by simp [Input.result,yes]⟩

#print axioms queried
#print axioms compare
#print axioms checkedRoom
#print axioms test
#print axioms pushed
#print axioms unchanged
#print axioms returned

end Capacity
end Makoto.S1.Raw.Full.Calls.Separation.Generic
