import ConcreteScalarEval

namespace NiuePay.ConcreteScalar

inductive Parameter where
  | plain
  | signed64
  | bits (width : Nat)
  | dynamic (slot : Nat)

structure Target where
  params : Array Parameter
  code : Cmd

abbrev Frame := Array Nat
def word (r : Frame) (i : Nat) := r[i]?.getD 0

def parameter (a : Words) (r : Frame) (p : Target) (i : Nat) : Value :=
  let v := word r (35+i)
  match p.params[i]?.getD .plain with
  | .plain => num v
  | .signed64 => num (a.signed 64 v)
  | .bits w => bits a w v
  | .dynamic slot => bits a (word r (35+slot)) v

def flagOffset : Flag → Nat
  | .n => 3
  | .z => 2
  | .c => 1
  | .v => 0
  | .q => 4
  | .ge => 5

def readWord (r : Frame) : Port → Nat
  | .pc => word r 1
  | .sp => word r 2
  | .flag f => word r 3 >>> flagOffset f
  | .gpr i => if i < 31 then word r (4+i) else 0

def sourceState (p : Target) (r : Frame) : State SailBank :=
  ⟨fun k => BitVec.ofNat k.width (readWord r k), { arg := parameter vectors r p }⟩

def targetState (p : Target) (r : Frame) : State CBank :=
  ⟨fun k => readWord r k % (2^k.width), { arg := parameter integers r p }⟩

def packedFlags (b : CBank) : Nat :=
  b (.flag .v) + 2*b (.flag .c) + 4*b (.flag .z) + 8*b (.flag .n) +
  16*b (.flag .q) + 32*b (.flag .ge)

def observe (s : State CBank) : Option Frame :=
  if s.cells.trapped then none else
  some (#[s.bank .pc, s.bank .sp, packedFlags s.bank] ++
        ((List.range 31).map (fun i => s.bank (.gpr i))).toArray)

def sourceOutcome (p : Target) (r : Frame) : Option Frame :=
  observe (compileState (run sail p.code (sourceState p r)))

def targetOutcome (p : Target) (r : Frame) : Option Frame :=
  observe (run runtime p.code (targetState p r))

theorem start (p : Target) (r : Frame) :
    compileState (sourceState p r) = targetState p r := by
  simp only [compileState, sourceState, targetState, widthAgreement]
  rfl

theorem postState (p : Target) (r : Frame) : sourceOutcome p r = targetOutcome p r := by
  rw [sourceOutcome, targetOutcome, simulation, start]

#print axioms start
#print axioms postState
end NiuePay.ConcreteScalar
