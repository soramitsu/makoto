import EchoNetwork

/-! Every prefix of the record stream is funded by earlier receives.
    A single round may send more than it receives. A complete line
    can span two receives. Ordered interleavings preserve this bound. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000

def Funded : Nat → List Record → Prop
  | _, [] => True
  | u, r :: rs =>
    r.fits ∧ r.acknowledged.length ≤ u + r.received.length ∧
    Funded (u + r.received.length - r.acknowledged.length) rs

variable {p : Schema.Program} {obs : Machine.Obs} {xs : List Int} {u : Nat}
  {conn : Int} {w t : IOState obs} {rs : List Record}
  {n : Nat} {input : Calls.Oracle} {send : EchoBuffer.Send (IOState obs)}

theorem Network.funded (run : Network p conn input send n w xs u rs t) : Funded u rs := by
  induction run with
  | limit | filled | closed => trivial
  | stop _ batch _ =>
    obtain ⟨_,_,_,bound,_⟩ := batch.account
    exact ⟨batch.fits,bound,by trivial⟩
  | @more _ w xs u out _ _ _ batch next _ ih =>
    obtain ⟨_,_,_,bound,_,ready,again⟩ := batch.account
    have counted := congrArg List.length (again next).2.2
    rw [List.length_append,List.length_append,ready.length] at counted
    obtain ⟨_,_,size⟩ := batch.read.positive batch.positive
    have fit := batch.read.ready.fits
    have len : (EchoBuffer.view xs u).length = u := by
      have same := congrArg List.length batch.read.appended
      rw [batch.read.ready.length,List.length_append,size] at same
      omega
    rw [len] at counted
    refine ⟨batch.fits,bound,?_⟩
    dsimp only [record]
    rw [← counted,Nat.add_sub_cancel_left]
    exact ih

inductive Interleaves : List Record → List Record → List Record → Prop where
  | empty : Interleaves [] [] []
  | left {r a b c} : Interleaves a b c → Interleaves (r :: a) b (r :: c)
  | right {r a b c} : Interleaves a b c → Interleaves a (r :: b) (r :: c)

theorem Interleaves.funded {a b c : List Record} {x y : Nat}
    (order : Interleaves a b c) (one : Funded x a) (two : Funded y b) :
    Funded (x+y) c := by
  induction order generalizing x y with
  | empty => trivial
  | @left r a b c _ ih =>
    obtain ⟨fit,le,next⟩ := one
    refine ⟨fit,by omega,?_⟩
    rw [show x+y+r.received.length-r.acknowledged.length =
      (x+r.received.length-r.acknowledged.length)+y by omega]
    exact ih next two
  | @right r a b c _ ih =>
    obtain ⟨fit,le,next⟩ := two
    refine ⟨fit,by omega,?_⟩
    rw [show x+y+r.received.length-r.acknowledged.length =
      x+(y+r.received.length-r.acknowledged.length) by omega]
    exact ih one next

inductive Scheduled (p : Schema.Program) : List Record → Prop where
  | empty : Scheduled p []
  | service {obs : Machine.Obs} {send : EchoBuffer.Send (IOState obs)}
      {n conn input w xs rs t} : Network p conn input send n w xs 0 rs t → Scheduled p rs
  | merge {a b c} : Scheduled p a → Scheduled p b → Interleaves a b c → Scheduled p c

theorem Scheduled.funded (order : Scheduled p rs) : Funded 0 rs := by
  induction order with
  | empty => trivial
  | service run => exact run.funded
  | merge _ _ order ih jh => exact order.funded ih jh

#print axioms Network.funded
#print axioms Interleaves.funded
#print axioms Scheduled.funded
end Makoto.S1.HostLive.StaticFlow.Worker
