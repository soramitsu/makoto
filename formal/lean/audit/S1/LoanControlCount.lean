import LoanControlCore
import LoanControlSimulation

namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured
open Control
open Fixture (Row)
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

def contract (n : Nat) (final : Value) (v : Option Value) (s : Frame) :=
  v = some (.num .u16 n) ∧ s 1 = some final ∧
  s 0 = some (.num .u8 n) ∧ s 2 = some (.num .u8 0) ∧
  s 3 = some (.num .u16 n) ∧ s 4 = some (.scalar (.flag false))

/-- Reuse the one-step local obligations with *independent* choices
for the loop head and for the next block. -/
theorem checked {p : Schema.Program} {n : Nat} (link : Corresponds p prog)
    (fit : n ≤ 255) (x y u v : Row) :
    pre (model p) count (returns (contract n (written x y u v)))
      (argument n (rows x y u v)) := by
  intro choice
  obtain ⟨s,setup,init⟩ := Loop.entry link fit choice.val x y u v
  refine ⟨s,setup,fun k t => ∃ i, Loop.Inv n (written x y u v) i k t,⟨n,0,init⟩,?_⟩
  rintro k t ⟨i,live⟩ guardOrder
  have next (c : Choice) := (Loop.wp_iff _).mp
    (Loop.rules link n (written x y u v) i k t live c.val c.property)
  obtain ⟨h,head,rule⟩ := next guardOrder
  have eq (c : Choice) : Loop.block p c.val Loop.code.head t = some h := by
    exact head
  cases k with
  | zero =>
    refine ⟨h,false,head,?_,?_⟩
    · have fact := rule.1
      change h 4 = _ at fact
      simp [model,fact]
    intro c
    obtain ⟨h',hread,_,tail⟩ := next c
    rw [eq] at hread
    cases hread
    obtain ⟨out,run,r,read,post⟩ := (Loop.wp_iff _).mp tail
    have final := post.1
    simp only [Loop.observe,Prod.mk.injEq] at final
    exact ⟨out,run,r,read,congrArg some final.1,final.2.1,post.2⟩
  | succ k =>
    refine ⟨h,true,head,?_,?_⟩
    · have fact := rule.1
      change h 4 = _ at fact
      simp [model,fact]
    intro c
    obtain ⟨h',hread,_,body⟩ := next c
    rw [eq] at hread
    cases hread
    obtain ⟨out,run,live'⟩ := (Loop.wp_iff _).mp body
    exact ⟨out,run,k,Nat.lt_succ_self k,i+1,live'⟩

theorem released {p : Schema.Program} (bytes : Windows.CoreBytes.Projected raw Schema.decode p)
    {n : Nat} (fit : n ≤ 255) (x y u v : Row) (o : Nat → Choice) :
    ∃ r t i, contract n (written x y u v) r t ∧ ∃ bound, ∀ fuel, bound ≤ fuel →
      run p 9 7 o (argument n (rows x y u v)) fuel = some ⟨.ret r,t,i⟩ := by
  cases projected.unique bytes
  exact total actual (checked linked fit x y u v) o

theorem prefix_safe {p : Schema.Program} (bytes : Windows.CoreBytes.Projected raw Schema.decode p)
    {n : Nat} (fit : n ≤ 255) (x y u v : Row) (o : Nat → Choice) :
    decode p 9 7 = some count ∧ ∃ val out i, contract n (written x y u v) val out ∧
      ∀ z, Control.Path (tick (model p) o) (.enter count [] (argument n (rows x y u v)) 0) z →
        Control.Path (tick (model p) o) z (.unwind ⟨.ret val,out,i⟩ []) ∧
        (z = .unwind ⟨.ret val,out,i⟩ [] ∨ ∃ y, tick (model p) o z = some y ∧
          Control.Path (tick (model p) o) y (.unwind ⟨.ret val,out,i⟩ [])) := by
  cases projected.unique bytes
  obtain ⟨⟨label,t,i⟩,post,finished⟩ := stack_sound (checked linked fit x y u v) o 0
  cases label with
  | normal | jump _ _ => exact False.elim post
  | ret val => exact ⟨actual,val,t,i,post,finished⟩

#print axioms prefix_safe
#print axioms checked
#print axioms released
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured
