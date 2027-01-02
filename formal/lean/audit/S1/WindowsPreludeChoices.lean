import WindowsPreludeTransport

/-! The prefix length and yield count are hints. They can vary with
    the argument and stream. Bound both from checked executions, so
    they need not be part of the caller's specification. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prelude
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Domain (Plan Tuple)
open Invocation (Request Report)
open Raw.Full.Goal

def call (q : Request) (xs : Tuple) (i : Calls.Oracle) (n : Nat) :=
  {q with args := xs, input := i, sizes := {q.sizes with prefixSteps := n}}

def limit (q : Request) := q.fuel + Prefix.limitFor q

variable {k : Nat} {bs : List UInt8} {q : Request} {early : Tape}
    {a : Report} {d : Plan} {depth : Nat}

theorem bounds (ok : translate k bs q = some (early,a)) :
    early.length = q.sizes.prefixSteps ∧ q.sizes.prefixSteps ≤ q.fuel ∧ k < q.budget.steps := by
  have h := reconstructed ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,len,_,_,_,_,_,_,_,_,_,_,_,ticks,_,room,_⟩ := granted h.ran
  obtain ⟨z,_,_,_,_,_,paid,⟨suffix,order,_⟩,_⟩ :=
    allRuns h.scan h.cover h.observedAll 0 (fun _ => false) 0
  rw [order,List.length_append,List.length_replicate] at paid
  rw [len] at paid
  rw [ticks] at room
  exact ⟨len,Nat.le_trans (Nat.le_add_right _ _) paid,
    Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left _ _)) room⟩

theorem source (ready : Domain.Ready bs depth d) (ok : translate k bs q = some (early,a)) :
    a.core = d.core ∧ a.entry = d.entry ∧ a.no.caller = d.fn ∧ a.table = d.table := by
  have gen := reconstructed ok
  obtain ⟨_,_,fn,_⟩ := evaluated gen.ran
  obtain ⟨table,_,atFn⟩ := ready
  obtain ⟨p,pair⟩ := Prod.mk.inj (Option.some.inj (gen.table.symm.trans table))
  obtain ⟨j,rows⟩ := Prod.mk.inj pair
  rw [p,j] at fn
  exact ⟨p,j,Option.some.inj (fn.symm.trans atFn),rows⟩

theorem covered {n : Nat} {xs : Tuple} {u i : Calls.Oracle}
    (ok : translate k bs (call q xs u n) = some (early,a))
    (goals : Invocation.AllGoals a) (same : Prefix.Agree (limit q) u i) :
    n ≤ q.fuel ∧ k < q.budget.steps ∧
      ∃ v, verify k bs (call q xs i n) a.grant a.refusal = some (early,v) ∧
        v.leaves = a.leaves := by
  obtain ⟨_,le,lt⟩ := bounds ok
  have short : Prefix.Agree (width (call q xs u n)) (call q xs u n).input i :=
    same.mono (Nat.add_le_add_right le (Prefix.limitFor q))
  have run := sameEvidence (i := i) ok goals short
  have eq : {call q xs u n with input := i} = call q xs i n := rfl
  rw [eq] at run
  exact ⟨le,lt,run⟩

#print axioms bounds
#print axioms source
#print axioms covered
end Makoto.S1.Cooperative.Network.Typed.Fork.Prelude
