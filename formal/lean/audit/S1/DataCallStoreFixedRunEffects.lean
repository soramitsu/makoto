import DataCallStoreFixed

/-! Compute the actual SliceSwap step, including the array loan, the
    constant operands and the return to the caller's sole mutable slot. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.FixedSwap
open Schema Goal
open Exchange (byte dst span)
open Generic.Published (builtin)
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

variable {b : Budget} {xs : List UInt8} {n k : Nat}

def cfg (bad : Bool) (k : Nat) : Config Window := ⟨⟨1,[.block ⟨body bad,k⟩],false,false⟩,[],k⟩
def input (xs : List UInt8) : Store := {locals := values xs}
def state (bad : Bool) (xs : List UInt8) (b : Budget) := boot (caller bad) 1 (input xs) b

theorem prepared (len : xs.length = 3) (bad : Bool) :
    prepare (program bad) (caller bad) (values xs) = some (input xs) :=
  Calls.ready (checkedAll (accepted bad) 1 (caller bad) rfl rfl) (admissible len bad)

theorem begins (len : xs.length = 3) (depth : 0 < b.depth) (bad : Bool) :
    Begins (program bad) 1 (values xs) b (caller bad) (cfg bad 0) (input xs) :=
  ⟨depth,rfl,rfl,rfl,prepared len bad⟩

theorem three (len : xs.length = 3) : ∃ a b c, xs = [a,b,c] := by
  rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨_,_⟩⟩⟩⟩ <;> simp_all

theorem left : constant (.Int "0" .Usize) = some (number 0 .Usize) := by cbv
theorem right : constant (.Int "2" .Usize) = some (number 2 .Usize) := by cbv
theorem beyond : constant (.Int "3" .Usize) = some (number 3 .Usize) := by cbv

def vacant : Store := {locals := [.node .array [empty,empty,empty]]}

theorem taken (x y z : UInt8) :
    Full.take (input [x,y,z]) dst true = some (Generic.array [x,y,z],vacant) := by
  simp [vacant,Full.take,partly,rowAt,cut,Full.locate,dst,input,values,Generic.array,resolve,get,guard,
    Value.kind,Kind.row,Value.children,Row.fill,Row.value,Store.replace,patch,
    Value.live,Value.every,filled,Generic.octet,number]

private theorem frame : framed builtin = true := by decide
private theorem formals : builtin.params = [⟨0,.RefMut⟩,⟨1,.Value⟩,⟨2,.Value⟩] := rfl

private theorem got (bad : Bool) (x y z : UInt8) (b : Budget) :
    Full.take (state bad [x,y,z] b).live.store dst (elems (program bad) builtin 0) =
      some (Generic.array [x,y,z],vacant) := taken x y z

def lentArgs (x y z : UInt8) : List Value :=
  [Generic.array [x,y,z],number 0 .Usize,number 2 .Usize]

theorem operated (x y z : UInt8) :
    operate .SliceSwap (lentArgs x y z) = some (lentArgs z y x,[],unit) := rfl

theorem collected (x y z : UInt8) :
    collect [] [(0,some dst)] {locals := lentArgs x y z} =
      some ([(some dst,Generic.array [x,y,z])],{locals := [empty,number 0 .Usize,number 2 .Usize]}) := by
  simp [collect,lentArgs,Full.take,partly,Full.locate,cut,resolve,get,patch,Store.replace,guard,
    Generic.liveSlice]

theorem restored (x y z : UInt8) :
    restore [] [(some dst,Generic.array [x,y,z])] vacant = some (input [x,y,z]) := by
  simp [restore,vacant,give,rowAt,dst,cut,Full.locate,resolve,get,guard,Value.kind,Kind.row,
    Value.children,patch,Row.fill,Row.value,Value.owners,Kind.owns,Store.replace,empty,
    Generic.array,Generic.octet,number,Value.live,Value.every,filled,input,values]

theorem swap (len : xs.length = 3) (b : Budget) :
    effectAt machine engine (program false) (caller false) (state false xs b)
      (cfg false 0).live.stack = .ok {data := state false xs.reverse b} := by
  obtain ⟨x,y,z,rfl⟩ := three len
  change serve _ _ .SliceSwap builtin none 0 (args false) [] = _
  have lent : lend (program false) (elems (program false) builtin)
      (state false [x,y,z] b).live.store 0 builtin.params (args false) =
      some (lentArgs x y z,[],[(0,some dst)],vacant) := by
    simp only [formals,got,args,Bool.false_eq_true,if_false,lend,pass,readOperand,left,right]
    rfl
  have noRest : builtin.locals.length - (lentArgs x y z).length = 0 := rfl
  have fn : (program false).fns[0]? = some builtin := rfl
  have views : (state false [x,y,z] b).live.views = [] := rfl
  simp [serve,frame,lent,steady,operated,answer,fn,noRest,collected,views,resume,restored,
    seen,show builtin.ret = Ty.Unit by rfl,fits,unit,empty,number,Value.owners,Kind.owns,Value.live,
    Value.every,filled,result,guard,require,must,Bind.bind,Except.bind,pure,Except.pure]
  rfl

theorem onePastEffect (len : xs.length = 3) (b : Budget) :
    effectAt machine engine (program true) (caller true) (state true xs b)
      (cfg true 0).live.stack = .error .invalid := by
  obtain ⟨x,y,z,rfl⟩ := three len
  change serve _ _ .SliceSwap builtin none 0 (args true) [] = _
  simp only [serve,frame,formals,got,args,if_true,lend,pass,readOperand,left,beyond]
  rfl

theorem last (xs : List UInt8) (b : Budget) :
    effectAt machine engine (program false) (caller false) (state false xs b)
      (cfg false 1).live.stack = .ok {data := state false xs b,result := some unit} := rfl

theorem shaped (len : xs.length = 3) (b : Budget) :
    engine.shape (program false) (caller false) (state false xs b) = true :=
  (bootShape (p := program false) (f := caller false) (fid := 1) (b := b) (g := caller false)
    (input := noInput) rfl).trans (Calls.prepared (prepared len false)).2.2.2.2.2

theorem canFinish (len : xs.length = 3) (b : Budget) :
    engine.finish (program false) (caller false) (state false xs b) unit = true := by
  have back : loansOf (caller false) = [(0,some dst)] := rfl
  have views : viewsOf (caller false) = [] := rfl
  have fn : (program false).fns[1]? = some (caller false) := rfl
  have decl : (caller false).locals[0]? = some ⟨.Source "xs" 0,ty,false,false,span⟩ := rfl
  have ret : (caller false).ret = Ty.Unit := rfl
  change finish (program false) _ _ = _
  simp [finish,state,boot,input,seen,views,back,fn,ret,intact,decl,values,Generic.array,
    unit,Value.live,Value.every,filled,fits,ty,byte,Generic.octet,number,
    List.all_eq_true,Generic.byteOk,len]

#print axioms swap
#print axioms onePastEffect
#print axioms canFinish
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.FixedSwap
