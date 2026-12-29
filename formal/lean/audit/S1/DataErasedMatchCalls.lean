import DataErasedMatchVerify

/-! Invariance at actual ordinary-call entry, including arbitrary
    functions before and after the ghost sites. Only the initial
    cursor is projected. Calls still enter the original callee bodies. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved
open Schema
set_option autoImplicit false
set_option maxHeartbeats 7100000
set_option maxRecDepth 8192

def projected (p : Program) (i : Nat) (args : List Value) (b : Budget) (n : Nat)
    (input : Calls.Oracle := Calls.noInput) : Calls.Result :=
  if b.depth = 0 then .rejected .limit 0 0 else
  match p.fns[i]? with
  | some f =>
    match f.body,Calls.prepare p f args with
    | some body,some s => drive machine Calls.engine p f b n (first i (body.map slotOf))
        (Calls.boot f i s b input)
    | _,_ => .rejected .invalid 0 0
  | none => .rejected .invalid 0 0

theorem entry (p : Program) (i : Nat) (args : List Value) (b : Budget) (n : Nat)
    (input : Calls.Oracle) :
    Transcript (Calls.enter p i args b n input) (projected p i args b n input) := by
  simp only [Calls.enter,projected,beginAt]
  split
  · exact .rejected _ _ _
  cases p.fns[i]? with
  | none => exact .rejected _ _ _
  | some f =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases f.body with
    | none => exact .rejected _ _ _
    | some body =>
      simp only [Option.bind_some,Option.pure_def]
      cases Calls.prepare p f args with
      | none => exact .rejected _ _ _
      | some s => exact paired calls (initial i body) p f (Calls.boot f i s b input) b n

theorem fromBytes {bs : List UInt8} {p : Program} (read : Erased.read bs = some p)
    (i : Nat) (args : List Value) (b : Budget) (n : Nat) (input : Calls.Oracle) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧
    Transcript (Calls.enter p i args b n input) (projected p i args b n input) := by
  rw [exactRead] at read
  exact ⟨Raw.uniqueAt read,entry p i args b n input⟩

#print axioms entry
#print axioms fromBytes
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved
