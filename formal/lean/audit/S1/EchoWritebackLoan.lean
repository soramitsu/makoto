import EchoWritebackRun
import EchoDrain

/-! The worker lends every element of the array to shift. The three
    actual arguments are those in the standalone shift proof. Its output
    fits the same loan and gives the actual worker a live array again. -/
namespace Makoto.S1.Raw.Full.Goal.EchoWriteback
open Schema HostLive EchoReceive
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6144

def shiftArgs : List Arg := [.Mut ⟨4,[]⟩,.Value (.Copy 23),.Value (.Copy 5)]
def shiftKind : StmtKind := .Call none (.Fn 6) shiftArgs []
def back : Calls.Targets := [(0,some ⟨4,[]⟩)]
def blank (n : Nat) : Full.Value := .node .array (List.replicate n Full.empty)
def holes (s : Store) (n : Nat) := put s 4 (blank n)
def finish (s : Store) (ys : List Int) := put (holes s ys.length) 4 (EchoParse.input ys)

structure Target (p : Schema.Program) (g : Func) : Prop where
  found : p.fns[6]? = some g
  params : g.params = [⟨0,.RefMut⟩,⟨1,.Value⟩,⟨2,.Value⟩]
  slice : Calls.elems p g 0 = true

variable {p : Schema.Program} {g : Func} {s : Store} {x y : Full.Value}
   {xs ys : List Int} {u k i n : Nat}

theorem arrayLive (xs : List Int) : (EchoParse.input xs).live = true := by
  simp [EchoParse.input,number,Value.live,Value.every,filled]

theorem arrayFree (xs : List Int) : (EchoParse.input xs).owners = [] := by
  have h : (xs.map fun x => number x .U8).flatMap Value.owners = [] := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [numberFree,ih]
  simp [EchoParse.input,Value.owners,Kind.owns,h]

theorem blankFree (n : Nat) : (blank n).owners = [] := by
  have h : (List.replicate n Full.empty).flatMap Value.owners = [] := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,ih,Full.empty,Value.owners,Kind.owns]
  simp [blank,Value.owners,Kind.owns,h]

theorem takeAll (h : Slots s) (read : s.locals[4]? = some (EchoParse.input xs)) :
    Full.take s ⟨4,[]⟩ true = some (EchoParse.input xs,holes s xs.length) := by
  have inside : 4 < s.locals.length := by have := h.capacity; omega
  have live := arrayLive xs
  have len : (xs.map fun x => number x .U8).length ≤ xs.length := by simp
  have take := List.take_of_length_le len
  have drop := List.drop_eq_nil_of_le len
  rw [List.getElem?_eq_getElem inside,Option.some.injEq] at read
  unfold EchoParse.input at live read
  simp [Full.take,Full.partly,rowAt,Full.cut,locate,resolve,Full.get,read,Value.kind,Kind.row,
    Value.children,Row.value,Row.fill,take,drop,live,Store.replace,inside,Full.patch,holes,blank,
    EchoParse.input,put,guard]

theorem giveAll (h : Slots s) (ys : List Int) :
    Full.give (holes s ys.length) ⟨4,[]⟩ (EchoParse.input ys) = some (finish s ys) := by
  have here : (holes s ys.length).locals[4]? = some (blank ys.length) := atSlot h (by decide) _
  have inside : 4 < (holes s ys.length).locals.length := by
    have := h.capacity; simp [holes,put]; omega
  have live := arrayLive ys
  have free := blankFree ys.length
  unfold EchoParse.input at live
  rw [List.getElem?_eq_getElem inside,Option.some.injEq] at here
  unfold blank at here free
  simp [Full.give,rowAt,Full.cut,locate,resolve,Full.get,here,Value.kind,Kind.row,Value.children,
    Row.value,Row.fill,live,free,Store.replace,inside,Full.patch,finish,EchoParse.input,put,guard]

theorem collectAll (here : s.locals[0]? = some (EchoParse.input ys)) :
    Calls.collect [] back s = some ([(some ⟨4,[]⟩,EchoParse.input ys)],put s 0 Full.empty) := by
  have inside := (List.getElem?_eq_some_iff.mp here).choose
  rw [List.getElem?_eq_getElem inside,Option.some.injEq] at here
  simp [Calls.collect,back,Full.take,Full.partly,Full.cut,locate,resolve,Full.get,here,arrayLive,
    Full.patch,Store.replace,put,guard,inside]

theorem borrow (target : Target p g) (h : Slots s) (array : s.locals[4]? = some (EchoParse.input xs))
    (used : s.locals[5]? = some (number u .Usize)) (frame : s.locals[23]? = some (number k .Usize)) :
    Calls.lend p (Calls.elems p g) s 0 g.params shiftArgs =
      some (EchoShiftInput.args xs k u,[],back,holes s xs.length) := by
  have got : (holes s xs.length).locals[23]? = some (number k .Usize) :=
    (putOther (by decide : 4 ≠ 23)).trans frame
  have left : (holes s xs.length).locals[5]? = some (number u .Usize) :=
    (putOther (by decide : 4 ≠ 5)).trans used
  simp [Calls.lend,Calls.pass,shiftArgs,target.params,target.slice,takeAll h array,
    copy got (numberLive ..) (numberFree ..),copy left (numberLive ..) (numberFree ..),
    EchoShiftInput.args,back]

theorem resume (h : Slots s) (up : Calls.Act) (views : up.views = []) (ys : List Int) :
    Calls.resume {up with store := holes s ys.length} none [(some ⟨4,[]⟩,EchoParse.input ys)]
      Full.unit = some (finish s ys) := by
  simp [Calls.resume,Calls.restore,views,giveAll h ys,Calls.result,guard]

theorem finished (h : Slots s) (ys : List Int) :
    Slots (finish s ys) ∧ (finish s ys).locals[4]? = some (EchoParse.input ys) ∧
    ∀ i, i ≠ 4 → (finish s ys).locals[i]? = s.locals[i]? := by
  have held : Slots (holes s ys.length) := h.put _ (blankFree ..)
  exact ⟨held.put _ (arrayFree ..),atSlot held (by decide) _,
    fun _ ne => (putOther (Ne.symm ne)).trans (putOther (Ne.symm ne))⟩

#print axioms borrow
#print axioms resume
end Makoto.S1.Raw.Full.Goal.EchoWriteback
