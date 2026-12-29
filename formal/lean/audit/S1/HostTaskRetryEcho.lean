import HostTaskRetryPeriod
import DataBytes

/-! A control-only test of the Windows listener. The decisions
    bypass the connection limit and take the negative accept edge.
    The caller still owes agreement with the data and host semantics. -/
namespace Makoto.S1.Raw.Retry
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Budget} {c : Config Window} {l : Loop}
    {xs : List Window} {k : Spine Window} {t cost : Nat} {ds : List Advice}


def negative : List Advice := List.replicate 9 {condition := false} ++ [{condition := true},{condition := false}]

def listener (code : Block) : Option Loop := match (code[21]? : Option Stmt) with
  | some ⟨.While [] (.Const (.Bool true)) [] [] body _,32,_⟩ =>
    some ⟨32,[],.Const (.Bool true),[],[],body⟩
  | _ => none

def inspect (p : Program) : Option Loop := do
  guard (p.entry == some 10)
  let f ← p.fns[10]?
  let l ← listener (← f.body)
  guard (scan p negative [machine.start l.body] == some 9)
  return l

def checked (bs : List UInt8) : Option (Program × Loop) := do
  let p ← decodeAll bs
  return (p,← inspect p)

variable {bs : List UInt8}

theorem properties (ok : inspect p = some l) :
    p.entry = some 10 ∧ (∃ f code, p.fns[10]? = some f ∧ f.body = some code ∧
      listener code = some l) ∧ l.head = [] ∧ scan p negative [machine.start l.body] = some 9 := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    guard,beq_iff_eq] at ok
  obtain ⟨_,entry,f,slot,code,src,x,found,_,ticks,rfl⟩ := ok
  have first : p.entry = some 10 := by split at entry <;> simp_all
  have cost : scan p negative [machine.start x.body] = some 9 := by split at ticks <;> simp_all
  refine ⟨first,⟨f,code,slot,src,found⟩,?_,cost⟩
  unfold listener at found
  split at found <;> cases found
  rfl

theorem repeated (ok : checked bs = some (p,l)) (c : Config Window)
    (k : Spine Window) (t n depth : Nat) :
    let b : Budget := ⟨t+n*10,depth⟩
    (∀ u, Represents bs u ↔ u = p) ∧
    run machine p b (top c l k t) (repeatPath negative n) = (.running,top c l k b.steps) ∧
    ∀ xs, run machine p b (top c l k t) (repeatPath negative n ++ ({condition := false}::xs)) =
      (.abort .steps,top c l k (b.steps+1)) := by
  simp only [checked,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at ok
  obtain ⟨_,dec,_,hit,rfl,rfl⟩ := ok
  obtain ⟨_,_,clear,price⟩ := properties hit
  exact ⟨uniqueAt dec,many clear price n (Nat.le_refl _) c k,
    fun xs => nextLimit clear price n rfl c k xs⟩

#print axioms properties
#print axioms repeated
end Makoto.S1.Raw.Retry
