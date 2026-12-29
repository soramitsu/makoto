import DataCallLocalHole

/-! The extra temporary remains empty at the actual call and after
    return. The checked bytes admit the weaker context for any budget. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local
open Schema Goal
open Exchange (code)
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536
namespace Hole

def wire : List UInt8 :=
  match Windows.CoreBytes.encode 256 (Schema.encode program) with
  | some (n,x) => Cert.Steps.unpack n x
  | none => []

theorem decoded : decodeAt 256 wire = some program := by evaluate

def observed : Result → Option (List Value × List Value)
  | .success out => do
    let atCall ← out.history[1]?
    return (atCall.live.store.locals,out.memory.live.store.locals)
  | .rejected .. => none

theorem exchanged :
    observed (entryAt 256 wire 1 Exchange.values ⟨4,1⟩ 4) =
      some (callStore.locals,Exchange.expected ++ [empty]) := by
  rw [entryRead decoded]
  cbv

theorem certified (b : Budget) (n : Nat) :
    (∀ q, Represents wire q ↔ q = program) ∧
    ((∃ out, entryAt 256 wire 1 Exchange.values b n = .success out ∧
       Ensures program 1 Exchange.values b n out ∧ Lengths program caller Exchange.values out) ∨
      ∃ why i ticks, entryAt 256 wire 1 Exchange.values b n = .rejected why i ticks ∧
        why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit]) := by
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  refine Local.fromBytes (points := [call]) (code := code) decoded accepted rfl rfl admissible ?_
    (fun _ m begins => tracks m begins)
  intro a mem
  obtain rfl := List.mem_singleton.mp mem
  exact valid

#print axioms decoded
#print axioms exchanged
#print axioms certified
end Hole
end Makoto.S1.Raw.Full.Calls.Separation.Local
