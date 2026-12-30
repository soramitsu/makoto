import ValidatorBridgeJoinTrace

/-! The static state records a bound even when its root is a slice.
    Rust tracks dynamic vector lengths only, in insertion order.
    Keep the full index witnesses for the checker and project only
    the visible vector endpoints for the external comparison. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Interprocedural.Observation
open Schema Raw Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 4096

open Static

def vector (p : Schema.Program) (f : Func) (s : St) (q : Schema.Place) : Bool :=
  (spot p f s q).any fun | .Vec _ => true | _ => false

def endpoints (p : Schema.Program) (f : Func) (s : St) (e : Bound) : List (Schema.Place × Nat) :=
  if vector p f s e.2.1 then Entry.measures e else []

def lengths (p : Schema.Program) (f : Func) (s : St) :=
  s.index.reverse.flatMap (endpoints p f s)

variable {p : Schema.Program} {f : Func} {s : St} {q : Schema.Place} {i j : Nat}

theorem typed : vector p f s q = true ↔ ∃ t, spot p f s q = some (.Vec t) := by
  unfold vector
  cases h : spot p f s q with
  | none => simp
  | some ty => cases ty <;> simp

theorem witnessed (hit : (q,i) ∈ lengths p f s) :
    (∃ t, spot p f s q = some (.Vec t)) ∧
    ∃ e ∈ s.index, (q,i) ∈ Entry.measures e := by
  obtain ⟨e,mem,part⟩ := List.mem_flatMap.mp hit
  unfold endpoints at part
  split at part
  · rename_i ok
    refine ⟨?_,e,List.mem_reverse.mp mem,part⟩
    obtain ⟨k,r,n⟩ := e
    cases k <;> cases n <;> simp [Entry.measures] at part
    · cases part.1; exact typed.mp ok
    · rcases part with h|h <;> cases h.1 <;> exact typed.mp ok
  contradiction

theorem range (ok : vector p f s q = true) :
    endpoints p f s (.Range i j,q,none) = [(q,i),(q,j)] := by
  simp [endpoints,ok,Entry.measures]

theorem chronological (a b : List Bound) :
    (a ++ b).reverse.flatMap (endpoints p f s) =
      b.reverse.flatMap (endpoints p f s) ++ a.reverse.flatMap (endpoints p f s) := by
  simp

#print axioms typed
#print axioms witnessed
#print axioms range
#print axioms chronological
end Makoto.S1.ValidatorBridge.Flow.Joins.Interprocedural.Observation
