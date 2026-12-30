import HostHeapEarlyReturnScan

/-! Require that no reachable route runs off the end of a function.
    Branches may choose different return operands and sites. The same
    table induction works for mutually recursive callees. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Early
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
  let out ← scan p f ids patience depth (Static.begin f) code
  guard out.isNone

def check (p : Schema.Program) (ids : List Nat) (patience depth : Nat) : Bool :=
  ids.all fun i => match p.fns[i]? with
    | some f => (inspect p ids patience depth f).isSome
    | none => false

variable {p : Schema.Program} {ids : List Nat} {patience depth n i : Nat} {g : Func}

theorem member (ok : check p ids patience depth = true)
    (mem : i ∈ ids) (index : p.fns[i]? = some g) :
    Calls.declared p g = true ∧
    ∃ code, g.body = some code ∧ scan p g ids patience depth (Static.begin g) code = some none := by
  unfold check at ok
  have pass := List.all_eq_true.mp ok i mem
  rw [index] at pass
  change (inspect p ids patience depth g).isSome = true at pass
  obtain ⟨_,pass⟩ := Option.isSome_iff_exists.mp pass
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.isNone_iff_eq_none] at pass
  obtain ⟨_,decl,code,found,_,ran,rfl⟩ := pass
  exact ⟨decl,code,found,ran⟩

theorem checked (obs : Obs) (ok : check p ids patience depth = true) (n : Nat) :
    Issued obs p ids n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i g mem index
    obtain ⟨decl,code,body,ran⟩ := member ok mem index
    refine ⟨decl,code,body,?_⟩
    intro child program owner
    subst p g
    cases n with
    | zero => exact exhausted
    | succ d => exact scanned child (ih d (by omega)) patience depth ran

#print axioms member
#print axioms checked
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Early
