import DataCallGuardRunBounds

/-! The loan protocol keeps the guard and scratch slot. The first hole
    never interferes with the second checked index, and restoration
    uses the original index tickets after the intrinsic returns. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Swap.Exec
open Schema
open Generic (array octet byteOk inputSize)
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

open Generic (pos targets holes outputs)
variable {xs : List UInt8} {ys : List Value} {i j d k : Nat} {x y : UInt8}

abbrev loaned (ys : List Value) (i j : Nat) := indexed ys i j (bit true)

theorem find (slot : (d = 3 ∧ k = i) ∨ (d = 4 ∧ k = j)) {v : Value}
    (atK : ys[k]? = some v) :
    Full.locate (loaned ys i j) (pos d) = some (.node .array ys,[k],v) := by
  rcases slot with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [Full.locate,loaned,indexed,pos,resolve,Kind.row,Store.nat,Generic.size,number,guard,atK,get]

theorem takeAt (slot : (d = 3 ∧ k = i) ∨ (d = 4 ∧ k = j)) (atK : ys[k]? = some (octet x)) :
    Full.take (loaned ys i j) (pos d) false = some (octet x,loaned (ys.set k empty) i j) := by
  simp only [Full.take,show partly (pos d) false = false by rfl,Bool.false_eq_true,if_false,find slot atK]
  simp [octet,number,Value.live,Value.every,filled,guard,patch,atK,loaned,indexed,pos,Store.replace]

theorem giveAt (slot : (d = 3 ∧ k = i) ∨ (d = 4 ∧ k = j)) (atK : ys[k]? = some empty) (x : UInt8) :
    give (loaned ys i j) (pos d) (octet x) = some (loaned (ys.set k (octet x)) i j) := by
  have notRow : rowAt (loaned ys i j) (pos d) = none := by
    simp only [rowAt,show cut (pos d).proj = none by rfl,find slot atK]
    simp [empty,Value.kind,Kind.row,guard]
  simp only [give,notRow,assign,find slot atK]
  simp [octet,number,Value.live,Value.every,filled,Value.owners,Kind.owns,guard,patch,atK,loaned,indexed,pos,Store.replace]


theorem borrow (atI : ys[i]? = some (octet x)) (atJ : ys[j]? = some (octet y)) (ne : i ≠ j) :
    lend P (elems P Exchange.swap) (loaned ys i j) 0 Exchange.swap.params loans =
      some ([octet x,octet y],[],targets,loaned (holes ys i j) i j) := by
  have l := takeAt (i := i) (j := j) (d := 3) (.inl ⟨rfl,rfl⟩) atI
  have r := takeAt (i := i) (j := j) (d := 4) (ys := ys.set i empty) (k := j) (x := y)
    (.inr ⟨rfl,rfl⟩) (by rw [List.getElem?_set_ne ne,atJ])
  change lend P _ _ 0 [⟨0,.RefMut⟩,⟨1,.RefMut⟩] [.Mut (pos 3),.Mut (pos 4)] = _
  have f : elems P Exchange.swap 0 = false := rfl
  have g : elems P Exchange.swap 1 = false := rfl
  simp [lend,pass,f,g,l,r,targets,holes]

theorem restored (li : i < ys.length) (lj : j < ys.length) (ne : i ≠ j) (x y : UInt8) :
    restore [] (outputs x y) (loaned (holes ys i j) i j) =
      some (loaned ((ys.set i (octet y)).set j (octet x)) i j) := by
  have l := giveAt (i := i) (j := j) (d := 3) (ys := holes ys i j) (k := i)
    (.inl ⟨rfl,rfl⟩) (by unfold holes; rw [List.getElem?_set_ne ne.symm,List.getElem?_set_self li]) y
  have r := giveAt (i := i) (j := j) (d := 4) (ys := (holes ys i j).set i (octet y)) (k := j)
    (.inr ⟨rfl,rfl⟩) (by unfold holes; rw [List.getElem?_set_ne ne,List.getElem?_set_self (by simpa using lj)]) x
  have same : ((holes ys i j).set i (octet y)).set j (octet x) = (ys.set i (octet y)).set j (octet x) := by
    unfold holes
    rw [List.set_comm empty (octet y) ne.symm,List.set_set,List.set_set]
  simp [outputs,restore,guard,l,r,same]

theorem returned (li : i < ys.length) (lj : j < ys.length) (ne : i ≠ j) (x y : UInt8) (b : Budget) :
    let prior := mem b (loaned (holes ys i j) i j)
    let after := mem b (loaned ((ys.set i (octet y)).set j (octet x)) i j)
    let child : State :=
      ⟨⟨0,⟨[octet x,octet y],[],[]⟩,[],targets,none⟩,prior.input,[prior.live],prior.room⟩
    answer P child ⟨[octet y,octet x],[],[]⟩ unit =
      .ok {data := {after with room := prior.room+1}} := by
  have fn : P.fns[0]? = some Exchange.swap := rfl
  have views : viewsOf F = [] := rfl
  simp [answer,fn,Generic.collected,mem,boot,views,seen,empty,Value.owners,Kind.owns,unit,Value.live,Value.every,filled,
    require,must,show Exchange.swap.ret = Ty.Unit by rfl,fits,resume,restored li lj ne,result,guard,
    Bind.bind,Except.bind,pure,Except.pure]

theorem serveAt (atI : ys[i]? = some (octet x)) (atJ : ys[j]? = some (octet y)) (ne : i ≠ j)
    (b : Budget) :
    serve P (mem b (loaned ys i j)) .MemSwap Exchange.swap none 0 loans [] =
      .ok {data := mem b (loaned ((ys.set i (octet y)).set j (octet x)) i j)} := by
  have li := (List.getElem?_eq_some_iff.mp atI).choose
  have lj := (List.getElem?_eq_some_iff.mp atJ).choose
  have given : lend P (elems P Exchange.swap) (mem b (loaned ys i j)).live.store 0
      Exchange.swap.params loans = _ := borrow atI atJ ne
  have len : Exchange.swap.locals.length = 2 := rfl
  have frame : framed Exchange.swap = true := by decide
  simp [serve,given,frame,len,require,must,steady,operate,Bind.bind,Except.bind,pure,Except.pure]
  have ret := returned li lj ne x y b
  dsimp only [mem,boot] at ret ⊢
  rw [ret]


theorem exchange (h : Generic.Input xs i j) (b : Budget) :
    perform P (mem b (state xs i j (bit true))) call.kind =
    .ok {data := mem b (state (Generic.swapped h) i j (bit true))} := by
  have left : (xs.map octet)[i]? = some (octet (xs[i]'h.left)) := by simp [h.left]
  have right : (xs.map octet)[j]? = some (octet (xs[j]'h.right)) := by simp [h.right]
  unfold state Generic.swapped
  rw [List.map_set,List.map_set]
  exact serveAt left right h.apart b

#print axioms borrow
#print axioms restored
#print axioms returned
#print axioms exchange
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Swap.Exec
