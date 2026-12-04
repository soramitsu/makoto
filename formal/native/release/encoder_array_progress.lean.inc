import ArrayWriteProgress

namespace Norito.Release.EncoderArray
open Norito.Release.ArrayWriteProgress
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

/-- Origin tags preserve the complete descriptor and cursor, while branch observations
    need only the layout, two writer flags, zero-length predicate and option tag. -/
inductive V | unknown | literal (n : Nat) | caller (reg : Nat) | writer | outDesc | inputDesc
  | frame (offset : Nat) | cursor | answer | layout | count
  deriving Inhabited, DecidableEq, BEq
structure Flags where
  layout : Layout
  failed : Bool
  marked : Bool
  empty : Bool
  success : Bool

structure CPU where
  r : Array V
  q : Array V := #[.unknown,.unknown]
  frame : Array V := Array.replicate 8 .unknown
  stack : Nat := 0
  pc : Nat := 0
  calls : Nat := 0
  zero : Bool := false
  failed : Bool
  marked : Bool
  cursor : V := .cursor
  deriving Inhabited

def initial (f : Flags) : CPU :=
  {r := ((Array.range 32).map V.caller).set! 0 .writer |>.set! 1 .outDesc |>.set! 2 .inputDesc,
   failed := f.failed, marked := f.marked}

private def num (f : Flags) (v : V) : Option Nat := match v with
  | .literal k => some k
  | .count => some (if f.empty then 0 else 1)
  | .layout => some (match f.layout with | .fixed => 0 | .compact => 1 | .dense => 2)
  | _ => none

private def CPU.put (s : CPU) (i : Nat) (v : V) := {s with r := s.r.set! i v}
private def CPU.save (s : CPU) (i : Nat) (v : V) := {s with frame := s.frame.set! i v}
inductive Next | go (s : CPU) | ret (s : CPU)

def branch (p imm bits : Nat) : Nat :=
  if imm < 2^(bits-1) then p+imm else p+imm-2^bits

/-- Decode this wrapper's AArch64 instruction subset. X19 through X30 survive
    a payload call except the link register. The caller's saved pair is restored
    by LDP. Descriptors are indivisible 16-byte loans copied by LDR/STP Q. -/
def step (ws : Array Nat) (base target : Nat) (f : Flags) (s : CPU) : Option Next := do
  let w ← ws[s.pc]?
  let next := {s with pc := s.pc+1}
  let rd := w % 32
  let rn := (w/32)%32
  let rt2 := (w/1024)%32
  let rm := (w/65536)%32
  let off := (w/1024)%4096
  let r := s.r
  if w = 0xd65f03c0 then
    guard (s.stack == 0 && (List.range' 19 12).all (fun j => r[j]! == .caller j) && r[0]! == .literal 0)
    return .ret s
  if w = 0xd10103ff then guard (s.stack == 0); return .go {next with stack := 64}
  if w = 0x910103ff then guard (s.stack == 64); return .go {next with stack := 0}
  if w &&& 0xffc003e0 = 0xa90003e0 then
    guard (s.stack == 64)
    let i := (w/32768)%128
    guard (i < 7)
    return .go ((next.save i r[rd]!).save (i+1) r[rt2]!)
  if w &&& 0xffc003e0 = 0xa94003e0 then
    guard (s.stack == 64)
    let i := (w/32768)%128
    guard (i < 7)
    return .go ((next.put rd s.frame[i]!).put rt2 s.frame[i+1]!)
  if w &&& 0xffc003e0 = 0x910003e0 then
    guard (s.stack == 64 && off < 64)
    return .go (next.put rd (.frame off))
  if w &&& 0xffc00000 = 0x3dc00000 then
    guard (off == 0 && rd < 2 && (r[rn]! == .inputDesc || r[rn]! == .outDesc))
    return .go {next with q := s.q.set! rd r[rn]!}
  if w = 0xad0007e0 then
    guard (s.stack == 64)
    return .go ((next.save 0 s.q[0]!).save 2 s.q[1]!)
  if w &&& 0xffc00000 = 0x39400000 then
    guard (r[rn]! == .writer)
    let flag ← if off = 24 then some s.failed else if off = 25 then some s.marked else none
    return .go (next.put rd (.literal flag.toNat))
  if w &&& 0xff000000 = 0x34000000 then
    let v ← num f r[rd]!
    return .go {next with pc := if v = 0 then branch s.pc ((w/32)%2^19) 19 else next.pc}
  if w &&& 0xff800000 = 0x52800000 then
    return .go (next.put rd (.literal ((w/32)%65536)))
  if w &&& 0xffe0ffe0 = 0xaa0003e0 then return .go (next.put rd r[rm]!)
  if w &&& 0xffc00000 = 0xf9400000 then
    if r[rn]! == .writer && off == 2 then return .go (next.put rd s.cursor)
    guard (rn == 31 && off == 1 && s.stack == 64 && s.frame[0]! == .inputDesc)
    return .go (next.put rd .count)
  if w &&& 0xffc00000 = 0xb9400000 then
    guard (r[rn]! == .writer && off == 0)
    return .go (next.put rd .layout)
  if w >>> 26 = 37 then
    let displacement := w % 2^26
    let here := base + 4*s.pc
    let dest := if displacement < 2^25 then here + 4*displacement else here - 4*(2^26-displacement)
    guard (dest == target && s.stack == 64)
    guard (r[0]! == .frame 16 && s.frame[2]! == .outDesc && r[1]! == .cursor &&
      r[2]! == .layout && r[3]! == .frame 0 && s.frame[0]! == .inputDesc)
    -- The imported payload theorem supplies the complete return and all data accesses.
    let saved := (Array.range 32).map fun j => if 19 ≤ j && j ≤ 29 then r[j]! else .unknown
    return .go {next with r := (saved.set! 0 (.literal f.success.toNat)).set! 1 .answer,
                          q := #[.unknown,.unknown], calls := s.calls+1}
  if w = 0xf2401c1f then
    let value ← num f r[0]!
    return .go {next with zero := value%256 == 0}
  if w &&& 0xff00001f = 0x54000000 then
    return .go {next with pc := if s.zero then branch s.pc ((w/32)%2^19) 19 else next.pc}
  if w &&& 0xffc00000 = 0xf9000000 then
    guard (r[rn]! == .writer && off == 2)
    return .go {next with cursor := r[rd]!}
  if w &&& 0xffc00000 = 0x39000000 then
    guard (r[rn]! == .writer)
    let n ← num f r[rd]!
    guard (n ≤ 1)
    if off = 24 then return .go {next with failed := n == 1}
    guard (off == 25)
    return .go {next with marked := n == 1}
  if w = 0x7100053f then
    let value ← num f r[9]!
    return .go {next with zero := value == 1}
  if w = 0xfa400904 then
    let value ← num f r[8]!
    return .go {next with zero := if s.zero then value == 0 else true}
  if w = 0x1a9f07e8 then return .go (next.put 8 (.literal (!s.zero).toNat))
  none

structure EndState where
  calls : Nat
  failed : Bool
  marked : Bool
  cursor : V
  deriving DecidableEq, BEq

def execute (ws : Array Nat) (base target : Nat) (f : Flags) : Nat → CPU → Option (Nat × EndState)
  | 0,_ => none
  | n+1,s => do
    match ← step ws base target f s with
    | .go t => let (k,out) ← execute ws base target f n t; return (k+1,out)
    | .ret t => return (1,⟨t.calls,t.failed,t.marked,t.cursor⟩)

def post (f : Flags) : EndState :=
  if f.failed then ⟨0,true,f.marked,.cursor⟩
  else if f.success then ⟨1,false,f.marked || (decide (f.layout = .compact) && !f.empty),.answer⟩
  else ⟨1,true,f.marked,.cursor⟩

def certified (ws : Array Nat) (base target : Nat) (f : Flags) :=
  ((execute ws base target f 50 (initial f)).map fun (n,result) => 0 < n && n ≤ 50 && decide (result = post f)).getD false

def passed (a : Args) (failed marked : Bool) : Flags :=
  ⟨a.layout,failed,marked,a.count == 0,(expected a).isSome⟩

end Norito.Release.EncoderArray
