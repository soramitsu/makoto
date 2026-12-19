import Values

/-! The linear part of a caller's frame. Each occupied slot holds one
boxed word. The ordinary scalar execution separately keeps the word for
arithmetic and entry snapshots, even after its owning slot is consumed. -/
namespace Makoto.S1.Linear

abbrev Live := List Nat

def boxed (x : Int) : Value := .box (.num .u32 x)

def Owns (xs : Live) (s : Frame) : Prop :=
  ∀ i, (i ∈ xs → ∃ x, s i = some (boxed x)) ∧ (i ∉ xs → s i = none)

inductive Action where
  | move (src dst : Nat)
  | drop (src : Nat)
  | send (taken : List Nat) (dst : Option Nat)
  deriving DecidableEq

def clear (xs : Live) (i : Nat) := xs.filter (· != i)

def consume : List Nat → Live → Option Live
  | [],xs => some xs
  | i :: is,xs => if i ∈ xs then consume is (clear xs i) else none

def put (xs : Live) : Option Nat → Option Live
  | none => some xs
  | some i => if i ∈ xs then none else some (i :: xs)

def transfer : Action → Live → Option Live
  | .drop i, xs => consume [i] xs
  | .move i j, xs => consume [i] xs >>= fun ys => put ys (some j)
  | .send is dst, xs => consume is xs >>= fun ys => put ys dst

def install (s : Frame) (dst : Option Nat) (x : Value) : Option Frame :=
  match dst with
  | none => some s
  | some j => if (s j).isNone then some (setSlot s j (some x)) else none

-- A call consumes all moved arguments before installing the result.
-- The ownership proof is uniform over every word the callee may return.
def applyAction (s : Frame) (result : Int) : Action → Option Frame
  | .drop i => dropPlace s ⟨i,[]⟩
  | .move i j => do
    let (v,t) ← operand s (.move i)
    install t (some j) v
  | .send is dst => do
    let (_,t) ← operands s (is.map Operand.move)
    install t dst (boxed result)

variable {s t : Frame} {i j : Nat} {xs ys : Live} {is : List Nat} {dst : Option Nat}

theorem clear_mem : j ∈ clear xs i ↔ j ∈ xs ∧ j ≠ i := by simp [clear]

theorem Owns.clear_slot (h : Owns xs s) (i : Nat) :
    Owns (clear xs i) (setSlot s i none) := by
  intro j
  by_cases eq : j = i
  · simp [clear_mem,setSlot,eq]
  · simpa [clear_mem,setSlot,eq] using h j

theorem Owns.add (h : Owns xs s) (i : Nat) (x : Int) :
    Owns (i :: xs) (setSlot s i (some (boxed x))) := by
  intro j
  by_cases eq : j = i
  · exact ⟨fun _ => ⟨x,if_pos eq⟩,fun m => (m (by simp [eq])).elim⟩
  · simpa [setSlot,eq] using h j

theorem consume_mem (ok : consume is xs = some ys) (i : Nat) :
    i ∈ ys ↔ i ∈ xs ∧ i ∉ is := by
  induction is generalizing xs with
  | nil => cases ok; simp
  | cons j js ih =>
    rw [consume] at ok
    split at ok
    case isFalse => contradiction
    rw [ih ok,clear_mem]
    simp [and_assoc]

theorem consume_unique (ok : consume is xs = some ys) : is.Nodup ∧ is ⊆ xs := by
  induction is generalizing xs with
  | nil => simp
  | cons i is ih =>
    rw [consume] at ok
    split at ok
    case isFalse => contradiction
    rename_i live
    obtain ⟨unique,subset⟩ := ih ok
    exact ⟨List.nodup_cons.mpr ⟨fun m => (clear_mem.mp (subset m)).2 rfl,unique⟩,
      List.cons_subset.mpr ⟨live,fun _ m => (clear_mem.mp (subset m)).1⟩⟩

theorem remove_live {x : Int} (live : s i = some (boxed x)) :
    operand s (.move i) = some (boxed x,setSlot s i none) ∧
    dropPlace s ⟨i,[]⟩ = some (setSlot s i none) ∧ operand s (.copy i) = none := by
  simp only [operand,readSlot,live,dropPlace,readView,view]
  exact ⟨rfl,rfl,rfl⟩

theorem consume_exec (ok : consume is xs = some ys) (h : Owns xs s) :
    ∃ vs t, operands s (is.map Operand.move) = some (vs,t) ∧ Owns ys t ∧
      vs = is.map (fun i => (s i).getD .vacant) := by
  induction is generalizing xs s with
  | nil => cases ok; exact ⟨[],s,rfl,h,rfl⟩
  | cons i is ih =>
    rw [consume] at ok
    split at ok
    case isFalse => contradiction
    obtain ⟨x,live⟩ := (h i).1 (by assumption)
    obtain ⟨vs,t,tail,out,rfl⟩ := ih ok (h.clear_slot i)
    refine ⟨_,t,?_,out,rfl⟩
    rw [List.map_cons,List.map_cons,operands,(remove_live live).1]
    have stable : is.map (fun j => (setSlot s i none j).getD .vacant) =
        is.map (fun j => (s j).getD .vacant) := by
      apply List.map_congr_left
      intro j mem
      rw [slot_frame _ _ (clear_mem.mp ((consume_unique ok).2 mem)).2]
    rw [stable] at tail
    simp [tail,live]

theorem install_exec {x : Int} (ok : put xs dst = some ys) (h : Owns xs s) :
    ∃ t, install s dst (boxed x) = some t ∧ Owns ys t := by
  cases dst with
  | none => cases ok; exact ⟨s,rfl,h⟩
  | some j =>
    rw [put] at ok
    split at ok
    case isTrue => contradiction
    cases ok
    exact ⟨_,by simp [install,(h j).2 (by assumption)],h.add j x⟩

theorem transfer_exec {a : Action} (ok : transfer a xs = some ys)
    (h : Owns xs s) (result : Int) :
    ∃ t, applyAction s result a = some t ∧ Owns ys t := by
  cases a with
  | drop i =>
    rw [transfer,consume] at ok
    split at ok
    case isFalse => contradiction
    cases ok
    obtain ⟨_,live⟩ := (h i).1 (by assumption)
    exact ⟨_,(remove_live live).2.1,h.clear_slot i⟩
  | move i j =>
    rw [transfer,consume] at ok
    split at ok
    case isFalse => contradiction
    obtain ⟨x,live⟩ := (h i).1 (by assumption)
    change put (clear xs i) (some j) = some ys at ok
    obtain ⟨t,done,out⟩ := install_exec (x := x) (xs := clear xs i) ok (h.clear_slot i)
    exact ⟨t,by simp [applyAction,(remove_live live).1,done],out⟩
  | send is dst =>
    obtain ⟨zs,read,stored⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨vs,u,step,next,_⟩ := consume_exec read h
    obtain ⟨t,done,out⟩ := install_exec (x := result) stored next
    exact ⟨t,by simp [applyAction,step,done],out⟩

end Makoto.S1.Linear
