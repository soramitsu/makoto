import CrcReadLaneTail
namespace Norito.Release.CrcReadWide
open Makoto.Crc64 Makoto.Crc64Fold Norito.Crc64Schedule Norito.Crc64Machine
open CrcLaneDecode (remW)
open CrcReadLaneTail (Regs Count)
set_option maxRecDepth 16000

/-- Integer operands seen by SIMD instructions. MOVZ/MOVK only build compile-time
    constants in these blocks; the other inputs refer to incoming GPRs. -/
inductive G where | reg (r : Nat) | lit (x : Word) | plus (g : G) (a : Nat) | sub (g : G) (a : Nat) deriving DecidableEq, Inhabited

inductive V where
  | reg (r : Nat) | mem (offset : Nat) | low (x : G) | both (x : G)
  | mul (high : Bool) (a b : V) | xor (a b : V)
  deriving DecidableEq, Inhabited

def G.val (s : Regs) : G → Word
  | .reg r => s.x r | .lit x => x
  | .plus g a => g.val s + BitVec.ofNat 64 a | .sub g a => g.val s - BitVec.ofNat 64 a
def V.val (s : Regs) (input : Nat → Wide) : V → Wide
  | .reg r => s.v r
  | .mem off => input off
  | .low x => (x.val s).setWidth 128
  | .both x => x.val s ++ x.val s
  | .mul upper a b =>
    let half := if upper then hi else lo
    clmul (half (a.val s input)) (half (b.val s input))
  | .xor a b => a.val s input ^^^ b.val s input

structure Symbolic where
  x : Array G
  v : Array V
  ptr : Nat
  deriving DecidableEq

def base : Symbolic := ⟨((List.range 32).map G.reg).toArray,((List.range 32).map V.reg).toArray,0⟩

def laneOp (s : Symbolic) (w : Nat) : Option Symbolic := do
  let d := w%32
  let n := (w/32)%32
  let m := (w/65536)%32
  let u := w &&& 0xfffffc00
  let op := w &&& 0xffe0fc00
  let h := w &&& 0xffc00000
  if op=0x0ee0e000 ∨ op=0x4ee0e000 then
    return {s with v := s.v.set! d (.mul (op==0x4ee0e000) s.v[n]! s.v[m]!)}
  if op=0x6e201c00 then return {s with v := s.v.set! d (.xor s.v[n]! s.v[m]!)}
  if u=0x9e670000 then return {s with v := s.v.set! d (.low s.x[n]!)}
  if u=0x4e080c00 then return {s with v := s.v.set! d (.both s.x[n]!)}
  let mov := w &&& 0xff800000
  if mov=0xd2800000 ∨ mov=0xf2800000 then
    let shift := 16*((w/2^21)%4)
    let part := BitVec.ofNat 64 (((w/32)%65536) <<< shift)
    if mov=0xd2800000 then return {s with x := s.x.set! d (.lit part)}
    let .lit old := s.x[d]! | none
    return {s with x := s.x.set! d (.lit ((old &&& ~~~(BitVec.ofNat 64 (65535 <<< shift))) ||| part))}
  if n=10 ∧ (h=0xad400000 ∨ h=0xacc00000) ∧ ((w/2^15)%128)<64 then
    let post := h==0xacc00000
    let k := 16*((w/2^15)%128)
    let off := s.ptr+(if post then 0 else k)
    return {s with v := (s.v.set! d (.mem off)).set! ((w/1024)%32) (.mem (off+16)),
                   x := if post then s.x.set! 10 (.plus s.x[10]! k) else s.x, ptr:=s.ptr+(if post then k else 0)}
  if n=10 ∧ h=0x3dc00000 then return {s with v:=s.v.set! d (.mem (s.ptr+16*((w/1024)%4096)))}
  if n=10 ∧ d=10 ∧ h=0x91000000 then return {s with ptr:=s.ptr+(w/1024)%4096,x:=s.x.set! 10 (.plus s.x[10]! ((w/1024)%4096))}
  match CrcReadSchedule.decode 0 w with
    | some (.ctl (.branch ..)) | some (.ctl (.cmp ..)) | some (.ctl (.jump ..)) => return s
    | some (.ctl (.consume k)) => return {s with x:=s.x.set! 11 (.sub s.x[11]! k)}
    | some (.ctl .fromTemp) => return {s with x:=s.x.set! 11 s.x[14]!}
    | some (.ctl (.subTmp k)) => return {s with x:=s.x.set! 14 (.sub s.x[11]! k)}
    | _ => none

def interpret (p : Nat) : Option Symbolic := (CrcReadSchedule.raw p).bind (·.foldlM laneOp base)

def exec (p : Nat) (s : Regs) (input : Nat → Wide) : Option Regs := (interpret p).map fun e =>
  ⟨fun i => e.x[i%32]!.val s,fun i => e.v[i%32]!.val s input⟩
