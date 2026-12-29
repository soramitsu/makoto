import DataCallGuardRunLend

/-! Completing the two ordinary guard steps and the return updates
    neither the borrowed slice nor the two index tickets. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Swap.Exec
open Schema Goal
open Generic (array octet byteOk inputSize)
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

variable {xs : List UInt8} {i j : Nat} {b : Budget}

def arm (flag : Bool) (n : Nat) : Config Window :=
  ⟨⟨1,[.block ⟨if flag then [call] else [],n⟩,.block ⟨root,4⟩],false,false⟩,[],4+n⟩

def exitAt (ticks : Nat) : Config Window :=
  ⟨⟨1,[.block ⟨root,4⟩],false,false⟩,[],ticks⟩

abbrev tested (xs : List UInt8) (i j : Nat) := state xs i j (bit (decide (i ≠ j)))

theorem cmp (xs : List UInt8) (i j : Nat) (b : Budget) :
    effectAt machine engine P F (mem b (state xs i j empty)) (cfg 2).live.stack =
      .ok {data := mem b (tested xs i j)} := by
  change perform P _ (.Let 5 (.Binary .Ne (.Copy 3) (.Copy 4))) = _
  simp [mem,boot,perform,touched,taken,moved,inside,Full.perform,Full.compute,require,must,
    readOperand,load,Full.locate,resolve,get,Value.live,Value.every,filled,Value.owners,Kind.owns,
    Value.kind,assign,patch,Store.replace,viewsOf,params,mutsOf,
    loansOf,tested,state,indexed,Generic.size,number,F,P,caller,program,binary,bit,kin,
    same,sameAll,Bind.bind,Except.bind,pure,Except.pure,guard]
  omega

theorem pick (xs : List UInt8) (i j : Nat) (flag : Bool) (b : Budget) :
    effectAt machine engine P F (mem b (state xs i j (bit flag))) (cfg 3).live.stack =
      .ok {data := mem b (state xs i j (bit flag)),advice := {condition := flag}} := by
  change perform P _ (.If (.Copy 5) [call] []) = _
  simp [mem,boot,perform,touched,moved,inside,Full.perform,Full.branch,require,must,
    readOperand,load,Full.locate,resolve,get,Value.live,Value.every,filled,Value.owners,Kind.owns,
    viewsOf,params,mutsOf,loansOf,state,indexed,F,P,caller,program,bit,
    Bind.bind,Except.bind,pure,Except.pure,guard]

theorem last (xs : List UInt8) (i j : Nat) (flag : Bool) (b : Budget) (ticks : Nat) :
    effectAt machine engine P F (mem b (state xs i j (bit flag))) (exitAt ticks).live.stack =
      .ok {data := mem b (state xs i j (bit flag)),result := some unit} := by rfl

theorem canFinish (h : Small xs i j) (flag : Bool) (b : Budget) :
    engine.finish P F (mem b (state xs i j (bit flag))) unit = true := by
  have back : loansOf F = [(0,some Exchange.dst)] := rfl
  have views : viewsOf F = [] := rfl
  have fn : P.fns[1]? = some F := rfl
  have ty : F.locals[0]? = some ⟨.Source "xs" 0,.Slice Exchange.byte,false,false,Exchange.span⟩ := rfl
  have ret : F.ret = Ty.Unit := rfl
  change Calls.finish P _ _ = _
  simp [Calls.finish,mem,boot,state,indexed,seen,views,back,fn,ret,intact,ty,Generic.size,Value.owners,
    Kind.owns,number,bit,empty,unit,Value.live,Value.every,filled,fits,Exchange.byte,octet,List.all_eq_true,
    byteOk,h.len]

#print axioms cmp
#print axioms pick
#print axioms canFinish
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Swap.Exec
