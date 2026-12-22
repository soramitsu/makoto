import DropActions
import ProjectedFields

/-! Link the leaf check to actual address-free frame operations at an
arbitrary nested field. The enclosing value, layout and focus come
from the caller. A vacant field may be a record whose final live child
has just been released. -/
namespace Makoto.S1.Drops.Fields
open Loans

def Aligned (c : Cell) (v : Value) :=
  if c.live then v.allowed .release = true ∧ v.mustCopy = false
  else v.empty = true

theorem unreadable {v : Value} (h : v.empty = true) (mode : Access) :
    v.allowed mode = false := by
  cases v <;> try contradiction
  case vacant => rfl
  case record k xs =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have off : x.empty = true := (Bool.and_eq_true_iff.mp h).1
      simp [Value.allowed,allowedAll,unreadable off mode]

variable {layout : Layout} {s : Store} {h : Holes} {frame : Frame}
    {r i : Nat} {fields : List Nat} {pack : Value → Value} {v w : Value}

def atField (r : Nat) (fields : List Nat) (i : Nat) : Place :=
  ⟨r,fields.map Proj.field ++ [.field i]⟩

def key (r : Nat) (fields : List Nat) (i : Nat) : Path := r :: (fields ++ [i])

def rootAfter (pack : Value → Value) : Option Value :=
  let result := pack .vacant
  if result.empty then none else some result

private theorem last (f : Frame) (r : Nat) (x y : Option Value) :
    setSlot (setSlot f r x) r y = setSlot f r y := by
  funext i
  by_cases e : i = r <;> simp [setSlot,e]

theorem release (input : Models layout h s)
    (member : key r fields i ∈ layout)
    (ok : allowed h (key r fields i) .release = true)
    (focus : Focus frame r (atField r fields i).path pack)
    (value : Aligned (s (key r fields i)) v) :
    let f := setSlot frame r (some (pack v))
    let t := setSlot frame r (rootAfter pack)
    dropPlace f (atField r fields i) = some t ∧
    readView t (atField r fields i) = none ∧
    dropPlace t (atField r fields i) = none ∧
    Aligned (change s (key r fields i) .release (key r fields i)) .vacant := by
  have present := live input ok member List.prefix_rfl
  rw [Aligned,if_pos present] at value
  have seen := focus.view_at v
  have gone := focus.view_at .vacant
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · simp [atField] at seen
    simp [dropPlace,readView,atField,seen,value.1,value.2,rootAfter,last]
  · simp [atField] at gone
    unfold rootAfter
    dsimp only
    split
    · simp [readView,view,atField,setSlot]
    · simp [readView,atField,gone,Value.allowed]
  · simp [atField] at gone
    unfold rootAfter
    dsimp only
    split
    · simp [dropPlace,readView,view,atField,setSlot]
    · simp [dropPlace,readView,atField,gone,Value.allowed]
  · simp [Aligned,change,update,Value.empty]

theorem install (input : Models layout h s)
    (member : key r fields i ∈ layout)
    (ok : allowed h (key r fields i) .install = true)
    (focus : Focus frame r (atField r fields i).path pack)
    (value : Aligned (s (key r fields i)) v)
    (fresh : w.allowed .release = true ∧ w.mustCopy = false) :
    let f := setSlot frame r (some (pack v))
    v.empty = true ∧ readView f (atField r fields i) = none ∧
    assign f (atField r fields i) w = some (setSlot frame r (some (pack w))) ∧
    Aligned (change s (key r fields i) .install (key r fields i)) w := by
  have absent := vacant input ok member List.prefix_rfl
  rw [Aligned,if_neg (by simp [absent])] at value
  have seen := focus.view_at v
  simp [atField] at seen
  exact ⟨value,by simp [readView,atField,seen,unreadable value],
    by simp [assign,atField,seen,last],by simpa [Aligned,change,update] using fresh⟩

-- Witness the leak that a possible hole must not hide. After disposing of
-- either child and the tail, the opposite vector is still readable. Its
-- release clears the entire root. No assumption on the three lengths is
-- needed, and the old and new contents need not differ.
def vector (xs : List UInt8) : Value :=
  .vector (xs.map fun n => Value.num .u8 n.toNat) xs.length

theorem bytes (xs : List UInt8) (mode : Access) (ok : mode ≠ .copy) :
    (vector xs).allowed mode = true := by
  have all : allowedAll mode (xs.map fun n => Value.num .u8 n.toNat) = true := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,allowedAll,ih]
      rfl
  have access : (mode != Access.copy) = true := by cases mode <;> first | rfl | contradiction
  simp [vector,Value.allowed,access,all]

def outer (a b c : Value) := Value.record 1 [.record 0 [a,b],c]

theorem survivor (f : Frame) (xs ys zs : List UInt8) (split : Bool) :
    let first := atField 0 [0] (if split then 0 else 1)
    let other := atField 0 [0] (if split then 1 else 0)
    let start := setSlot f 0 (some (outer (vector xs) (vector ys) (vector zs)))
    ∃ afterArm afterTail,
      dropPlace start first = some afterArm ∧
      dropPlace afterArm (atField 0 [] 1) = some afterTail ∧
      (readView afterTail other).map View.value = some (vector (if split then ys else xs)) ∧
      dropPlace afterTail other = some (setSlot f 0 none) := by
  have releaseOK (vs : List UInt8) := bytes vs .release (by intro eq; cases eq)
  have readOK (vs : List UInt8) := bytes vs .read (by intro eq; cases eq)
  cases split <;>
    simp [dropPlace,atField,readView,view,descend,View.child,outer,setSlot,releaseOK,readOK,
      show ∀ vs, (vector vs).empty = false from fun _ => rfl,
      show ∀ vs, (vector vs).mustCopy = false from fun _ => rfl,
      Value.empty,emptyFields,last]

end Makoto.S1.Drops.Fields
