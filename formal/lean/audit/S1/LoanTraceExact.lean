import LoanTraceHistory

/-! The interpreter makes n step calls and exactly one final dispatch.
Its frame, including otherwise unobserved slots, equals the direct
source-ordered answer. Slot five is vacant only on the first step. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

def Active (n : Nat) (x y u v : Row) (k : Nat) (t : State) :=
  ∃ i a b, k+i = n ∧ Loop.Live t.frame k i (rows x y a b) ∧
    t.frame 5 = liveResult i k ∧ t.history.map tag = stamps n i ∧
    Loop.terminal t.frame k n (written x y a b) = Loop.answer n x y u v

def Exact (n : Nat) (x y u v : Row) (val : Option Value) (t : State) :=
  val = some (.num .u16 n) ∧ t.frame = (Loop.answer n x y u v).frame ∧
  t.history.map tag = none :: stamps n n

theorem init (n : Nat) (x y u v : Row) (c : Structured.Choice) :
    ∃ t, block merged c.val Loop.code.setup ⟨argument n (rows x y u v),[]⟩ =
      some t ∧ Active n x y u v n t := by
  let s := argument n (rows x y u v)
  let t := setSlot (setSlot s 2 (some (.num .u8 n))) 3 (some (.num .u16 0))
  refine ⟨⟨t,[]⟩,rfl,0,u,v,rfl,⟨rfl,rfl,rfl⟩,rfl,rfl,?_⟩
  unfold Loop.answer Loop.terminal
  congr 1
  funext j
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _+7 => rfl

theorem checks {n : Nat} (fit : n ≤ 255) (x y u v : Row) :
    Control.pre (model merged) Structured.count (post (Exact n x y u v))
      ⟨argument n (rows x y u v),[]⟩ := by
  intro setupOrder
  obtain ⟨t,setup,live⟩ := init n x y u v setupOrder
  refine ⟨t,setup,Active n x y u v,⟨n,live⟩,?_⟩
  rintro k ⟨s,log⟩ ⟨i,a,b,total,h,old,stampsEq,last⟩ order
  change Loop.Live s k i (rows x y a b) at h
  change s 5 = _ at old
  change log.map tag = _ at stampsEq
  refine ⟨_,decide (0 < k),phase h log order,?_,?_⟩
  · cases k <;> rfl
  cases k with
  | zero =>
    have eq : i = n := by omega
    subst i
    intro c
    obtain ⟨r,tagged,tail⟩ := finish (Loop.keep h false) log c
    refine ⟨_,tail,_,h.2.2,rfl,?_,?_⟩
    · exact (Loop.done h).trans (congrArg Loop.Answer.frame last)
    simp [tagged,stampsEq]
  | succ k =>
    intro c
    obtain ⟨r,tagged,body⟩ := iterate (Loop.keep h true) (by omega) log c
    let next := Loop.advanced (Loop.head s true) k (i+1) (written x y a b)
    refine ⟨⟨next,r::log⟩,body,k,Nat.lt_succ_self _,i+1,
      Joint.Dispatch.postLeft y a,Joint.Dispatch.postRight y b,by omega,?_,rfl,?_,?_⟩
    · exact (Loop.stable ..).1
    · have eq : n-i = k+1 := by omega
      have prior : Loop.head s true 5 = liveResult i (k+1) := old
      simp [stamps,tagged,prior,stampsEq,eq]
    have step := Loop.last k i (written x y a b) s
    rw [total,show k+(i+1) = n by omega] at step
    exact step.trans last

theorem execution {n : Nat} {x y u v : Row} {o : Nat → Structured.Choice}
    {val : Option Value} {t : State} {i : Nat} (fit : n ≤ 255)
    (runBoth : Execution merged 9 7 (argument n (rows x y u v)) o val t i) :
    Exact n x y u v val t := by
  obtain ⟨result,postOk,bound,evalOk⟩ := Control.sound (o := o) (i := 0) (checks fit x y u v)
  obtain ⟨limit,agree⟩ := runBoth.eval
  have eq := (agree (max bound limit) (by omega)).1
  simp [run,Structured.actual,evalOk (max bound limit) (by omega)] at eq
  subst result
  exact postOk

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced
