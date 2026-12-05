import Std

namespace Norito.Native.EntryAdapter

structure State where
  pc : BitVec 64
  reg : Fin 31 → BitVec 64
  sp : BitVec 64
  mem : BitVec 64 → BitVec 8

/-- The two A64 instruction forms used by the linked library entry adapter. -/
def step (w : BitVec 32) (s : State) : Option State :=
  if w &&& 0xffe0001f == 0x52800000 then
    let imm := ((w >>> 5) &&& 65535).zeroExtend 64
    some { s with pc := s.pc + 4, reg := fun r => if r = 0 then imm else s.reg r }
  else if w == 0xd65f03c0 then some { s with pc := s.reg 30 }
  else none

def returnsZero (mov ret : BitVec 32) (s : State) : Prop :=
  (step mov s >>= step ret) = some
    {s with pc := s.reg 30, reg := fun r => if r = 0 then 0 else s.reg r}

end Norito.Native.EntryAdapter
