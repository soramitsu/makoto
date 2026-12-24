import LoanControlCore

/-! Local proof obligations for primitive operations. Each predicate
states the numeric constraints, slot types, and effect on the next
store. None assumes an interpreter step succeeds. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured
open Fixture (Row)
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

structure Layout where
  slots : List Schema.Ty
  result : Schema.Ty

def layout (p : Schema.Program) (id : Nat) : Option Layout := do
  let f ← p.fns[id]?
  guard (f.locals.all fun v => !v.ghost)
  return ⟨f.locals.map (·.ty),f.ret⟩

def Fits (ty : Schema.Ty) : Scalar → Prop
  | .flag _ => ty = .Bool
  | .num .u8 n => ty = .Int .U8 ∧ 0 ≤ n ∧ n ≤ 255
  | .num .u16 n => ty = .Int .U16 ∧ 0 ≤ n ∧ n ≤ 65535
  | _ => False

def Slot (l : Layout) (i : Nat) (a : Scalar) :=
  ∃ ty, l.slots[i]? = some ty ∧ Fits ty a

def Write (l : Layout) (i : Nat) (a : Scalar) := 1 < i ∧ Slot l i a

def Loan (l : Layout) (s : Frame) (x y u v : Row) :=
  l.slots[1]? = some (.Array (.Struct 1) 2) ∧ s 1 = some (rows x y u v)

def atom (l : Layout) : Loop.Op → (Frame → Prop) → Frame → Prop
  | .copy i j,q,s => ∃ a, s j = some (.scalar a) ∧ Slot l j a ∧ Write l i a ∧
      q (setSlot s i (some (.scalar a)))
  | .zero16 i,q,s => Write l i (.num .u16 0) ∧ q (setSlot s i (some (.num .u16 0)))
  | .positive i j,q,s => ∃ n : Int, s j = some (.num .u8 n) ∧ Slot l j (.num .u8 n) ∧
      Write l i (.flag (decide (0 < n))) ∧
      q (setSlot s i (some (.scalar (.flag (decide (0 < n))))))
  | .increment i j,q,s => ∃ n : Int, s j = some (.num .u16 n) ∧ Slot l j (.num .u16 n) ∧
      0 ≤ n ∧ n < 65535 ∧ Write l i (.num .u16 (n+1)) ∧
      q (setSlot s i (some (.num .u16 (n+1))))
  | .dispatch,q,s => ∃ x y u v, Loan l s x y u v ∧ q (bindArray s (written x y u v))
  | .step,q,s => ∃ n : Int, s 2 = some (.num .u8 n) ∧ Slot l 2 (.num .u8 n) ∧
      0 < n ∧ n ≤ 255 ∧ Write l 5 (.num .u8 (n-1)) ∧
      ∃ x y u v, Loan l s x y u v ∧
        q (setSlot (bindArray s (written x y u v)) 5 (some (.num .u8 (n-1))))

def actions (l : Layout) : List Loop.Op → (Frame → Prop) → Frame → Prop
  | [],q,s => q s
  | a::b,q,s => atom l a (actions l b q) s

variable {p : Schema.Program} {l : Layout} {q : Frame → Prop} {s : Frame}

theorem restore_array {x y u v : Row} (h : Loan l s x y u v) :
    bindArray s (rows x y u v) = s := by
  funext i
  by_cases eq : i = 1
  · subst i; exact h.2.symm
  · exact slot_frame _ _ eq

theorem operation {a : Loop.Op} (link : Corresponds p prog) (ok : atom l a q s)
    (c : Choice) : ∃ t, Loop.applyOp p c.val s a = some t ∧ q t ∧ t 0 = s 0 := by
  cases a with
  | copy i j =>
    obtain ⟨v,read,_,write,last⟩ := ok
    exact ⟨_,by simp [Loop.applyOp,read],last,slot_frame _ _ (by have := write.1; omega)⟩
  | zero16 i =>
    exact ⟨_,rfl,ok.2,slot_frame _ _ (by have := ok.1.1; omega)⟩
  | positive i j =>
    obtain ⟨n,read,_,write,last⟩ := ok
    exact ⟨_,by simp [Loop.applyOp,read,Value.num],last,slot_frame _ _ (by have := write.1; omega)⟩
  | increment i j =>
    obtain ⟨n,read,_,lo,hi,write,last⟩ := ok
    exact ⟨_,by simp [Loop.applyOp,read,Value.num,lo,hi,guard],last,slot_frame _ _ (by have := write.1; omega)⟩
  | dispatch =>
    obtain ⟨x,y,u,v,loan,last⟩ := ok
    have exec := physical_exit link s x y u v c.property
    dsimp only at exec
    rw [restore_array loan] at exec
    exact ⟨_,exec,last,rfl⟩
  | step =>
    obtain ⟨n,read,_,lo,hi,_,x,y,u,v,loan,last⟩ := ok
    have exec := physical link s x y u v ⟨lo,hi⟩ c.property
    have same : retained s n (rows x y u v) = s := by
      unfold retained
      rw [restore_array loan]
      funext i
      by_cases eq : i = 2
      · subst i; exact read.symm
      · exact slot_frame _ _ eq
    dsimp only at exec
    rw [same] at exec
    exact ⟨_,exec,last,rfl⟩

theorem straight {ops : List Loop.Op} (link : Corresponds p prog)
    (ok : actions l ops q s) (c : Choice) :
    ∃ t, Loop.block p c.val ops s = some t ∧ q t ∧ t 0 = s 0 := by
  induction ops generalizing s with
  | nil => exact ⟨s,rfl,ok,rfl⟩
  | cons a b ih =>
    obtain ⟨u,first,rest,saved⟩ := operation (a := a) (l := l) (q := actions l b q) link ok c
    obtain ⟨t,next,done,frame⟩ := ih rest
    exact ⟨t,by simpa [Loop.block,List.foldlM,first] using next,done,frame.trans saved⟩

#print axioms operation
#print axioms straight
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured
