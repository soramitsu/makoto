import HostTypedDetach

/-! The two decoded Shared.clone declarations are heap operations.
    Neither can silently dispatch a scheduler action. -/
namespace Makoto.S1.Cooperative.Network.Typed.Detach
open Schema HostLive.StaticFlow.CellStep
open Mutex (Start)
open Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (root)
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

variable {V : Type} {p : Schema.Program} {b : Raw.Budget} {codes : Codes V}
    {q u c : Post.Config} {ad : Raw.Advice} {i : Nat}

open NativeProof.CoreJson

private def heap (f : Func) :=
  match field f.json "intrinsic" with
  | some (.obj [("Heap",_)]) => true
  | _ => false

private theorem apart (f : Func) (h : heap f = true) :
    ∃ op, f.intrinsic = some (.Heap op) := by
  let simple := fun (i : Option Intrinsic) =>
    heap {f with intrinsic := i,inlineAlways := false,contractCases := [],clearRegisters := false}
  have same : simple f.intrinsic = heap f := by
    dsimp only [simple]
    obtain ⟨_,_,_,a,b,c,_⟩ := f
    cases a <;> cases b <;> cases c <;> rfl
  have found := same.trans h
  cases tag : f.intrinsic with
  | none => rw [tag] at found; contradiction
  | some op =>
    rw [tag] at found
    cases op <;> first | exact ⟨_,rfl⟩ | contradiction

private theorem ordinaryClone {ty : Schema.Ty} {name : String}
    (ok : EchoShared.matchesRecord p i ty name .SharedClone = true)
    (dst src site : Nat) (span : Span) :
    decode p ⟨.Call (some dst) (.Fn i) [.Shared ⟨src,[]⟩] [],site,span⟩ = .ordinary := by
  obtain ⟨f,g,idx,decl,eq⟩ := EchoShared.sameRecord ok
  have tag : heap f = true := by
    unfold heap
    rw [eq]
    cases decl
    rfl
  obtain ⟨op,intrinsic⟩ := apart f tag
  simp [decode,idx,intrinsic]

theorem shared (ok : EchoDetach.check p = true) : EchoShared.check p = true := by
  have first := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).1).1
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp first).1).1

theorem copy (ok : EchoDetach.check p = true) (x : Stmt)
    {site dst k src : Nat}
    (read : EchoShared.instruction x = some (.copy site dst k src)) (which : k = 31 ∨ k = 32) :
    decode p x = .ordinary := by
  have good := shared ok
  simp only [EchoShared.check,EchoShared.declarations,Bool.and_eq_true] at good
  unfold EchoShared.instruction at read
  split at read <;> try simp only [Option.some.injEq] at read
  all_goals try contradiction
  case h_3 =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Prod.exists] at read
    obtain ⟨_,_,_,_,_,_,bad⟩ := read
    cases bad
  all_goals cases read
  rcases which with rfl | rfl
  · exact ordinaryClone good.1.2.1.1.1.2 _ _ _ _
  · exact ordinaryClone good.1.2.1.1.2 _ _ _ _

#print axioms copy
end Makoto.S1.Cooperative.Network.Typed.Detach
