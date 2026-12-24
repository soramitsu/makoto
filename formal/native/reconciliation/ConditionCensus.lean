import ConditionPrefix

/-! Direct successor addresses in the verified footprint. Both results
of a conditional branch count, even when its condition is unreachable.
Return destinations depend on the register file and are listed separately. -/
namespace NiuePay.Prefix
open HiddenRegisters (sites)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 500000000

inductive Edge where
  | direct (target : Nat)
  | fall (target : Nat)
  | register
  | unknown

def edges (pc w : Nat) : List Edge :=
  let next := Edge.fall ((pc+4)%2^64)
  if SailControl.isBranch w then
    match SailControl.fromSource pc w with
    | some .ret => [.register]
    | some (.jump t _) => [.direct t]
    | some (.flags t _) | some (.compare t _ _ _) | some (.test t _ _) => [.direct t,next]
    | none => [.unknown]
  else [next]

def allEdges := sites.flatMap (fun s => edges s.1 s.2)

def exits := allEdges.filterMap fun e =>
  match e with
  | .direct a => if SailPath.located a then none else some (true,a)
  | .fall a => if SailPath.located a then none else some (false,a)
  | _ => none

def destinations : List Nat :=
  [0x1001774d8, 0x100184994, 0x1001b8a8c, 0x1001b8a94, 0x1001b9048,
   0x1001b9390, 0x1001b939c, 0x1001b97ec, 0x1001ba16c, 0x1001ba308,
   0x1001ba5d8, 0x1001ba810, 0x1001ba840, 0x1001ba8d0, 0x1001ba8f4]

theorem census :
    allEdges.length = 1057 ∧
    (allEdges.filter (fun e => match e with | .unknown => true | _ => false)).length = 0 ∧
    (allEdges.filter (fun e => match e with | .register => true | _ => false)).length = 5 ∧
    exits.length = 71 ∧ (exits.filter Prod.fst).length = 68 ∧
    destinations.Nodup ∧ destinations.length = 15 ∧
    exits.all (fun x => destinations.contains x.2) = true ∧
    destinations.all (fun pc => (exits.map Prod.snd).contains pc) = true := by
  decide +kernel

theorem external (a : Nat) (h : a ∈ destinations) :
    a ∉ sites.map Prod.fst := by
  have outside : destinations.all (fun pc => !SailPath.located pc) = true := by decide +kernel
  have absent := List.all_eq_true.mp outside _ h
  rw [← SailPath.location]
  simp_all

#print axioms census
#print axioms external
end NiuePay.Prefix
