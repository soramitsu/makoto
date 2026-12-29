import DataCallGenericBounds

/-! Both loans use their original tickets. The first hole cannot
    obscure the second loan, and neither restoration changes length. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Generic
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

def pos (d : Nat) : Place := ⟨0,[.Index d]⟩
def targets : Targets := [(0,some (pos 3)),(1,some (pos 4))]

variable {xs : List UInt8} {ys : List Value} {i j d k : Nat} {x y : UInt8}

theorem find (slot : (d = 3 ∧ k = i) ∨ (d = 4 ∧ k = j)) {v : Value}
    (atK : ys[k]? = some v) :
    Full.locate (indexed ys i j) (pos d) = some (.node .array ys,[k],v) := by
  rcases slot with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [Full.locate,indexed,pos,resolve,Kind.row,Store.nat,size,number,guard,atK,get]

theorem takeAt (slot : (d = 3 ∧ k = i) ∨ (d = 4 ∧ k = j)) (atK : ys[k]? = some (octet x)) :
    Full.take (indexed ys i j) (pos d) false = some (octet x,indexed (ys.set k empty) i j) := by
  simp only [Full.take,show partly (pos d) false = false by rfl,Bool.false_eq_true,if_false,find slot atK]
  simp [octet,number,Value.live,Value.every,filled,guard,patch,atK,indexed,pos,Store.replace]

theorem giveAt (slot : (d = 3 ∧ k = i) ∨ (d = 4 ∧ k = j)) (atK : ys[k]? = some empty) (x : UInt8) :
    give (indexed ys i j) (pos d) (octet x) = some (indexed (ys.set k (octet x)) i j) := by
  have notRow : rowAt (indexed ys i j) (pos d) = none := by
    simp only [rowAt,show cut (pos d).proj = none by rfl,find slot atK]
    simp [empty,Value.kind,Kind.row,guard]
  simp only [give,notRow,assign,find slot atK]
  simp [octet,number,Value.live,Value.every,filled,Value.owners,Kind.owns,guard,patch,atK,indexed,pos,Store.replace]

def holes (ys : List Value) (i j : Nat) := (ys.set i empty).set j empty

theorem borrow (atI : ys[i]? = some (octet x)) (atJ : ys[j]? = some (octet y)) (ne : i ≠ j) :
    lend program (elems program Exchange.swap) (indexed ys i j) 0 Exchange.swap.params loans =
      some ([octet x,octet y],[],targets,indexed (holes ys i j) i j) := by
  have l := takeAt (i := i) (j := j) (d := 3) (.inl ⟨rfl,rfl⟩) atI
  have r := takeAt (i := i) (j := j) (d := 4) (ys := ys.set i empty) (k := j) (x := y)
    (.inr ⟨rfl,rfl⟩) (by rw [List.getElem?_set_ne ne,atJ])
  change lend program _ _ 0 [⟨0,.RefMut⟩,⟨1,.RefMut⟩] [.Mut (pos 3),.Mut (pos 4)] = _
  have f : elems program Exchange.swap 0 = false := rfl
  have g : elems program Exchange.swap 1 = false := rfl
  simp [lend,pass,f,g,l,r,targets,holes]

def outputs (x y : UInt8) : List (Option Place × Value) :=
  [(some (pos 3),octet y),(some (pos 4),octet x)]

theorem restored (li : i < ys.length) (lj : j < ys.length) (ne : i ≠ j) (x y : UInt8) :
    restore [] (outputs x y) (indexed (holes ys i j) i j) =
      some (indexed ((ys.set i (octet y)).set j (octet x)) i j) := by
  have l := giveAt (i := i) (j := j) (d := 3) (ys := holes ys i j) (k := i)
    (.inl ⟨rfl,rfl⟩) (by unfold holes; rw [List.getElem?_set_ne ne.symm,List.getElem?_set_self li]) y
  have r := giveAt (i := i) (j := j) (d := 4) (ys := (holes ys i j).set i (octet y)) (k := j)
    (.inr ⟨rfl,rfl⟩) (by unfold holes; rw [List.getElem?_set_ne ne,List.getElem?_set_self (by simpa using lj)]) x
  have same : ((holes ys i j).set i (octet y)).set j (octet x) = (ys.set i (octet y)).set j (octet x) := by
    unfold holes
    rw [List.set_comm empty (octet y) ne.symm,List.set_set,List.set_set]
  simp [outputs,restore,guard,l,r,same]

theorem collected (x y : UInt8) :
    collect [] targets ⟨[octet y,octet x],[],[]⟩ = some (outputs x y,⟨[empty,empty],[],[]⟩) := by
  simp [collect,targets,outputs,Full.take,partly,Full.locate,cut,resolve,get,patch,Store.replace,guard,
    octet,number,Value.live,Value.every,filled]

theorem returned (li : i < ys.length) (lj : j < ys.length) (ne : i ≠ j) (x y : UInt8) (b : Budget) :
    let prior := run b (indexed (holes ys i j) i j)
    let after := run b (indexed ((ys.set i (octet y)).set j (octet x)) i j)
    let child : State :=
      ⟨⟨0,⟨[octet x,octet y],[],[]⟩,[],targets,none⟩,prior.input,[prior.live],prior.room⟩
    answer program child ⟨[octet y,octet x],[],[]⟩ unit =
      .ok {data := {after with room := prior.room+1}} := by
  have fn : program.fns[0]? = some Exchange.swap := rfl
  have views : viewsOf caller = [] := rfl
  simp [answer,fn,collected,run,boot,views,seen,empty,Value.owners,Kind.owns,unit,Value.live,Value.every,filled,
    require,must,show Exchange.swap.ret = Ty.Unit by rfl,fits,resume,restored li lj ne,result,guard,
    Bind.bind,Except.bind,pure,Except.pure]

#print axioms borrow
#print axioms restored
#print axioms returned
end Makoto.S1.Raw.Full.Calls.Separation.Generic
