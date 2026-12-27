import DataCallRun

/-! Increasing available stack space changes only the room field.
    In particular it preserves the byte input cursor, including across
    a read, and the suspended frames of an intrinsic operation. -/
namespace Makoto.S1.HostReserve.VC.Depth
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def boost (k : Nat) (s : Calls.State) : Calls.State := {s with room := s.room+k}
def lifted (k : Nat) (d : Calls.Change) : Calls.Change := {d with data := boost k d.data}

def Tracks {α : Type} (up : α → α) (x y : X α) : Prop :=
  x = .error .limit ∨ y = match x with
    | .error why => .error why
    | .ok d => .ok (up d)

theorem Tracks.bind {α β : Type} {up : β → β} {x : X α} {a b : α → X β}
    (next : ∀ v, Tracks up (a v) (b v)) : Tracks up (x >>= a) (x >>= b) := by
  cases x with
  | error => exact .inr rfl
  | ok v => exact next v

theorem Tracks.thenDo {α β : Type} {up : α → α} {g : β → β} {x y : X α} {a b : α → X β}
    (first : Tracks up x y) (next : ∀ v, Tracks g (a v) (b (up v))) :
    Tracks g (x >>= a) (y >>= b) := by
  rcases first with rfl | rfl
  · exact .inl rfl
  cases x with
  | error => exact .inr rfl
  | ok v => exact next v

variable {p : Schema.Program} {s : Calls.State} {dst : Option Nat} {i : Nat}
  {args : List Schema.Arg} {ghosts : List Schema.Spec} {k : Nat}

theorem call : Tracks (lifted k) (Calls.call p s dst i args ghosts)
    (Calls.call p (boost k s) dst i args ghosts) := by
  unfold Calls.call
  apply Tracks.bind; intro g
  apply Tracks.bind; intro
  apply Tracks.bind; rintro ⟨vs,looks,back,t⟩
  apply Tracks.bind; intro
  cases room : s.room with
  | zero => left; rfl
  | succ m =>
    right
    simp only [boost,room,decide_eq_true (Nat.succ_pos m),
      decide_eq_true (Nat.succ_pos (m+k)),require,ite_true,bind,Except.bind,
      pure,Except.pure,lifted,Nat.succ_sub_one,Nat.succ_add]

theorem answer {t : Store} {v : Full.Value} :
    Tracks (lifted k) (Calls.answer p s t v) (Calls.answer p (boost k s) t v) := by
  unfold Calls.answer
  simp only [boost]
  cases s.saved with
  | nil => exact .inr rfl
  | cons up rest =>
    apply Tracks.bind; intro
    apply Tracks.bind; rintro ⟨_,_⟩
    apply Tracks.bind; intro
    apply Tracks.bind; intro
    right
    simp only [pure,Except.pure,lifted,boost,Nat.add_right_comm s.room k 1]

theorem serve {g : Func} {op : HeapOp} :
    Tracks (lifted k) (Calls.serve p s op g dst i args ghosts)
      (Calls.serve p (boost k s) op g dst i args ghosts) := by
  unfold Calls.serve
  apply Tracks.bind; intro
  apply Tracks.bind; rintro ⟨vs,looks,back,t⟩
  apply Tracks.bind; intro
  apply Tracks.bind; rintro ⟨ws,dead,v⟩
  apply Tracks.bind; intro
  apply Tracks.thenDo (up := lifted k)
  · apply answer
  intro d
  exact .inr rfl

theorem reach : Tracks (lifted k) (Calls.reach p s dst i args ghosts)
    (Calls.reach p (boost k s) dst i args ghosts) := by
  unfold Calls.reach
  apply Tracks.bind; intro g
  cases Calls.opOf g with
  | some => exact serve
  | none =>
    cases Calls.output g dst args ghosts with
    | some out =>
      unfold Calls.emit
      simp only [boost]
      split <;> exact .inr rfl
    | none =>
      dsimp only
      split
      · unfold Calls.receive
        apply Tracks.bind; intro
        exact .inr rfl
      · exact call

theorem perform {op : StmtKind} : Tracks (lifted k) (Calls.perform p s op)
    (Calls.perform p (boost k s) op) := by
  unfold Calls.perform
  apply Tracks.bind; intro
  apply Tracks.bind; intro
  split
  · exact reach
  · rename_i arg
    cases arg with
    | none => exact answer
    | some => apply Tracks.bind; rintro ⟨_,_⟩; exact answer
  · apply Tracks.bind; intro
    exact .inr rfl

theorem branch {o : Schema.Operand} : Tracks (lifted k) (Calls.branch s o)
    (Calls.branch (boost k s) o) := by
  unfold Calls.branch
  apply Tracks.bind; intro
  apply Tracks.bind; intro
  exact .inr rfl

end Makoto.S1.HostReserve.VC.Depth
