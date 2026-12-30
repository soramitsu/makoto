import HostHeapUnwindScan

/-! No pending jump may cross a function boundary. Closed summaries
    therefore implement the same recursive contract as early returns.
    Recursive calls continue to consume a unit before descent. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Unwind
open Early (Fits Exits Back)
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
  guard (out.next.isNone && out.exits.isEmpty)

def check (p : Schema.Program) (ids : List Nat) (patience depth : Nat) : Bool :=
  ids.all fun i => match p.fns[i]? with
    | some f => (inspect p ids patience depth f).isSome
    | none => false

variable {p : Schema.Program} {ids : List Nat} {patience depth n i : Nat} {g : Func}

theorem member (ok : check p ids patience depth = true)
    (mem : i ∈ ids) (index : p.fns[i]? = some g) :
    Calls.declared p g = true ∧
    ∃ code, g.body = some code ∧ scan p g ids patience depth (Static.begin g) code = some ⟨none,[]⟩ := by
  unfold check at ok
  have pass := List.all_eq_true.mp ok i mem
  rw [index] at pass
  change (inspect p ids patience depth g).isSome = true at pass
  obtain ⟨_,pass⟩ := Option.isSome_iff_exists.mp pass
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,Option.isNone_iff_eq_none,List.isEmpty_iff] at pass
  obtain ⟨_,decl,code,found,⟨_,_⟩,ran,noneNext,noExits⟩ := pass
  cases noneNext
  cases noExits
  exact ⟨decl,code,found,ran⟩

theorem checked (obs : Obs) (ok : check p ids patience depth = true) (n : Nat) :
    Early.Issued obs p ids n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i g mem index
    obtain ⟨decl,code,body,ran⟩ := member ok mem index
    refine ⟨decl,code,body,?_⟩
    intro child program owner
    subst p g
    cases n with
    | zero => exact Early.exhausted
    | succ d => exact closed (scanned child (ih d (by omega)) patience depth ran)

#print axioms member
#print axioms checked
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Unwind
