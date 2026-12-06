namespace Machine

inductive Val
  | writer | out | src | outSlot | srcSlot | pos | nextPos
  | caller19 | callerFP | callerLR | localFP | resume | unknown | num (n : Nat)
  deriving DecidableEq, Inhabited
open Val

structure State where
  x0 : Val := writer
  x1 : Val := out
  x2 : Val := src
  x3 : Val := unknown
  x8 : Val := unknown
  x9 : Val := unknown
  x19 : Val := caller19
  fp : Val := callerFP
  lr : Val := callerLR
  q0 : Val := unknown
  q1 : Val := unknown
  frame : Bool := false
  savedPair : Bool := false
  savedReturn : Bool := false
  descriptors : Bool := false
  eqFlag : Option Bool := none
  call : Option Bool := none
  advanced : Bool := false
  failed : Bool
  marked : Bool
  deriving Inhabited

def base (bytes : Bool) := if bytes then BYTES_PC else FIELD_PC
def raw (bytes : Bool) : Array Nat := if bytes then #BYTES_WORDS else #FIELD_WORDS
def targetPC := HELPER_PC

/-- A64 relative branches use a signed word displacement. -/
def target (pc imm width : Nat) : Option Nat :=
  let d : Int := if imm < 2^(width-1) then imm else (imm:Int)-2^width
  let to := (pc:Int)+4*d
  if to≥0 then some to.toNat else none

/-- Symbolic values represent arbitrary incoming descriptors, cursor and preserved registers.
    The pair writes at SP+32 and SP+48 save the incoming registers in disjoint stack slots.
    Each BL clobbers caller-save registers and returns the linked span tag and cursor. -/
def execute (code : Array Nat) (start : Nat) (l : Fin 3) (ok : Bool) :
    Nat → Nat → State → Option Nat
  | 0, _, _ => none
  | fuel+1, pc, s => do
    guard (start ≤ pc && (pc-start)%4==0)
    let w ← code[(pc-start)/4]?
    let next := execute code start l ok fuel (pc+4)
    let jump (take : Bool) := do
      let to ← target pc ((w >>> 5) % 2^19) 19
      execute code start l ok fuel (if take then to else pc+4) s
    match w with
    | 0x39406008 => guard (s.x0==writer); next {s with x8:=num s.failed.toNat}
    | 0x52800000 => next {s with x0:=num 0}
    | 0xd10103ff => guard (!s.frame); next {s with frame:=true}
    | 0xa9024ff4 => guard (s.frame && s.x19==caller19); next {s with savedPair:=true}
    | 0xa9037bfd =>
      guard (s.frame && s.fp==callerFP && s.lr==callerLR); next {s with savedReturn:=true}
    | 0x9100c3fd => guard s.frame; next {s with fp:=localFP}
    | 0xaa0003f3 => next {s with x19:=s.x0}
    | 0xf9400808 => guard (s.x0==writer); next {s with x8:=if s.advanced then nextPos else pos}
    | 0xb9400009 => guard (s.x0==writer); next {s with x9:=num l.val}
    | 0x3dc00021 => guard (s.x1==out); next {s with q1:=out}
    | 0x3dc00040 => guard (s.x2==src); next {s with q0:=src}
    | 0xad0007e0 => guard (s.frame && s.q0==src && s.q1==out); next {s with descriptors:=true}
    | 0x7100013f | 0x7100093f =>
      let num n := s.x9 | none
      next {s with eqFlag:=some (n==(w >>> 10)%4096)}
    | 0x1a9f07e2 | 0x1a9f17e2 =>
      let eq ← s.eqFlag
      next {s with x2:=num ((if w==0x1a9f07e2 then !eq else eq).toNat)}
    | 0x910043e0 => guard s.frame; next {s with x0:=outSlot}
    | 0x910003e3 => guard s.frame; next {s with x3:=srcSlot}
    | 0xaa0803e1 => next {s with x1:=s.x8}
    | 0xf2401c1f =>
      let num n := s.x0 | none
      next {s with eqFlag:=some (n%256==0)}
    | 0xf9000a61 =>
      guard (s.x19==writer && s.x1==nextPos); next {s with advanced:=true}
    | 0x39406668 => guard (s.x19==writer); next {s with x8:=num s.marked.toNat}
    | 0x52800028 => next {s with x8:=num 1}
    | 0x39006668 | 0x39006268 =>
      guard (s.x19==writer)
      let num n := s.x8 | none
      guard (n≤1)
      if w==0x39006668 then next {s with marked:=(n==1)} else next {s with failed:=(n==1)}
    | 0xb9400268 => guard (s.x19==writer); next {s with x8:=num l.val}
    | 0x7100051f | 0x7100011f =>
      let num n := s.x8 | none
      next {s with eqFlag:=some (n==(w >>> 10)%4096)}
    | 0x1a9f17e8 | 0x1a9f07e8 =>
      let eq ← s.eqFlag
      next {s with x8:=num ((if w==0x1a9f07e8 then !eq else eq).toNat)}
    | 0xa9437bfd =>
      guard (s.frame && s.savedReturn)
      next {s with fp:=callerFP, lr:=callerLR, savedReturn:=false}
    | 0xa9424ff4 =>
      guard (s.frame && s.savedPair)
      next {s with x19:=caller19, savedPair:=false}
    | 0x910103ff =>
      guard (s.frame && !s.savedReturn && !s.savedPair); next {s with frame:=false, descriptors:=false}
    | 0xd65f03c0 =>
      guard (!s.frame && s.fp==callerFP && s.lr==callerLR && s.x19==caller19)
      let num unit := s.x0 | none
      return s.advanced.toNat + 2*s.failed.toNat + 4*s.marked.toNat + 8*s.call.isSome.toNat +
        16*(s.call.getD false).toNat + 32*unit
    | _ =>
      if w >>> 26 == 37 then
        guard ((←target pc (w%2^26) 26)==targetPC)
        guard (s.frame && s.descriptors && s.call.isNone && s.x0==outSlot && s.x3==srcSlot && s.x1==pos)
        let num mode := s.x2 | none
        guard (mode≤1)
        next {s with
          call:=some (mode==1), lr:=resume, x0:=num ok.toNat, x1:=(if ok then nextPos else num 0),
          x2:=unknown, x3:=unknown, x8:=unknown, x9:=unknown, q0:=unknown, q1:=unknown, eqFlag:=none}
      else if w &&& 0xff00001f == 0x34000008 then
        let num n := s.x8 | none
        jump (n%2^32==0)
      else if w &&& 0xff00001f == 0x54000000 then jump (←s.eqFlag)
      else none

def run (bytes : Bool) (l : Fin 3) (failed marked ok : Bool) :=
  execute (raw bytes) (base bytes) l ok 48 (base bytes) {failed,marked}

theorem rowsMatch : ∀ (bytes : Bool) (l : Fin 3) (failed marked ok : Bool),
    run bytes l failed marked ok =
      some rows[(((bytes.toNat*3+l.val)*2+failed.toNat)*2+marked.toNat)*2+ok.toNat]! := by
  decide +kernel

end Machine
