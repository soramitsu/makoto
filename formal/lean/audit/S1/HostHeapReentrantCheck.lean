import HostHeapReentrantScan

/-! Close a proposed set of direct targets by checking every body
    once. The invariant starts at each declared entry and validates
    its own return. Joint induction on the requested fuel establishes
    the contracts even for self edges and mutual cycles. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Reentrant
open Layer (Kept)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def inspect (p : Schema.Program) (ids : List Nat) (patience depth : Nat) (f : Func) :
    Option Unit := do
  guard (Calls.declared p f)
  let code ← f.body
  let last ← code.getLast?
  let (u,_) ← scan p f ids patience depth (Static.begin f) code.dropLast
  guard (Across.exit p f u last.kind = true)

def check (p : Schema.Program) (ids : List Nat) (patience depth : Nat) : Bool :=
  ids.all fun i => match p.fns[i]? with
    | some f => (inspect p ids patience depth f).isSome
    | none => false

variable {p : Schema.Program} {ids : List Nat} {patience depth n i : Nat} {g : Func}

theorem member (ok : check p ids patience depth = true)
    (mem : i ∈ ids) (index : p.fns[i]? = some g) :
    Calls.declared p g = true ∧
    ∃ code arg last ep z a,
      g.body = some (code ++ [⟨.Return arg,last,ep⟩]) ∧
      scan p g ids patience depth (Static.begin g) code = some (z,a) ∧
      Across.exit p g z (.Return arg) = true := by
  unfold check at ok
  have pass := List.all_eq_true.mp ok i mem
  rw [index] at pass
  change (inspect p ids patience depth g).isSome = true at pass
  obtain ⟨_,pass⟩ := Option.isSome_iff_exists.mp pass
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Prod.exists] at pass
  obtain ⟨_,decl,full,found,⟨op,q,sp⟩,last,u,a,ran,exit⟩ := pass
  obtain ⟨code,rfl⟩ := List.getLast?_eq_some_iff.mp last
  rw [List.dropLast_concat] at ran
  change Across.exit p g u op = true at exit
  cases op <;> try contradiction
  exact ⟨decl,code,_,q,sp,u,a,found,ran,exit⟩

theorem checked (obs : Obs) (ok : check p ids patience depth = true) (n : Nat) :
    Issued obs p ids n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i g mem index
    obtain ⟨decl,code,arg,last,ep,z,_,body,ran,exit⟩ := member ok mem index
    refine ⟨decl,code,arg,last,ep,z,body,?_,exit⟩
    intro child program owner
    subst p g
    cases n with
    | zero => exact exhausted
    | succ d => exact scanned child (ih d (by omega)) patience depth ran

#print axioms member
#print axioms checked
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Reentrant
