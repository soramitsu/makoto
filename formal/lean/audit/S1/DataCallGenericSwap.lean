import DataCallGenericRestore

/-! Compute the result returned through both actual mutable loans.
    All indices and slice elements are parameters. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Generic
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

variable {xs : List UInt8} {ys : List Value} {i j : Nat} {x y : UInt8}

theorem serveAt (atI : ys[i]? = some (octet x)) (atJ : ys[j]? = some (octet y)) (ne : i ≠ j)
    (b : Budget) :
    serve program (run b (indexed ys i j)) .MemSwap Exchange.swap none 0 loans [] =
      .ok {data := run b (indexed ((ys.set i (octet y)).set j (octet x)) i j)} := by
  have li := (List.getElem?_eq_some_iff.mp atI).choose
  have lj := (List.getElem?_eq_some_iff.mp atJ).choose
  have given : lend program (elems program Exchange.swap) (run b (indexed ys i j)).live.store 0
      Exchange.swap.params loans = _ := borrow atI atJ ne
  have len : Exchange.swap.locals.length = 2 := rfl
  have frame : framed Exchange.swap = true := by decide
  simp [serve,given,frame,len,require,must,steady,operate,Bind.bind,Except.bind,pure,Except.pure]
  have ret := returned li lj ne x y b
  dsimp only [run,boot] at ret ⊢
  rw [ret]

def swapped (h : Input xs i j) := (xs.set i (xs[j]'h.right)).set j (xs[i]'h.left)

theorem swappedInput (h : Input xs i j) : Input (swapped h) i j := by
  exact ⟨by simpa [swapped] using h.bound,by simpa [swapped] using h.left,
    by simpa [swapped] using h.right,h.apart⟩

theorem third (h : Input xs i j) (b : Budget) :
    effectAt machine engine program caller (run b (callStore xs i j)) (cfg 2).live.stack =
    .ok {data := run b (callStore (swapped h) i j)} := by
  have left : (xs.map octet)[i]? = some (octet (xs[i]'h.left)) := by simp [h.left]
  have right : (xs.map octet)[j]? = some (octet (xs[j]'h.right)) := by simp [h.right]
  unfold callStore swapped
  rw [List.map_set,List.map_set]
  exact serveAt left right h.apart b

theorem last (xs : List UInt8) (i j : Nat) (b : Budget) :
    effectAt machine engine program caller (run b (callStore xs i j)) (cfg 3).live.stack =
    .ok {data := run b (callStore xs i j),result := some unit} := by rfl

theorem canFinish (h : Input xs i j) (b : Budget) :
    engine.finish program caller (run b (callStore xs i j)) unit = true := by
  have back : loansOf caller = [(0,some Exchange.dst)] := rfl
  have views : viewsOf caller = [] := rfl
  have fn : program.fns[1]? = some caller := rfl
  have ty : caller.locals[0]? = some ⟨.Source "xs" 0,.Slice Exchange.byte,false,false,Exchange.span⟩ := rfl
  have ret : caller.ret = Ty.Unit := rfl
  change finish program _ _ = _
  simp [finish,run,boot,callStore,indexed,seen,views,back,fn,ret,intact,ty,size,Value.owners,Kind.owns,number,
    unit,Value.live,Value.every,filled,fits,Exchange.byte,octet,List.all_eq_true,byteOk,h.bound]

theorem positions (h : Input xs i j) :
    (swapped h)[i]? = xs[j]? ∧ (swapped h)[j]? = xs[i]? ∧
    ∀ k, k ≠ i → k ≠ j → (swapped h)[k]? = xs[k]? := by
  unfold swapped
  constructor
  · rw [List.getElem?_set_ne h.apart.symm,List.getElem?_set_self h.left,List.getElem?_eq_getElem h.right]
  constructor
  · rw [List.getElem?_set_self (by simpa using h.right),List.getElem?_eq_getElem h.left]
  · intro k l r
    rw [List.getElem?_set_ne r.symm,List.getElem?_set_ne l.symm]

#print axioms serveAt
#print axioms third
#print axioms canFinish
#print axioms positions
end Makoto.S1.Raw.Full.Calls.Separation.Generic
