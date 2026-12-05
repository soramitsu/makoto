namespace Norito.Release.InitGuard
open Norito.Release.FinalGuard

def sint (n width : Nat) : Int :=
  if n < 2^(width-1) then n else (n : Int)-2^width

def atBase (rn depth fp : Nat) (delta : Int) (n : Nat) : Option Window :=
  if rn = 8 then some ⟨.result,delta,n⟩
  else if rn = 29 then some ⟨.stack,-(fp : Int)+delta,n⟩
  else if rn = 31 then some ⟨.stack,-(depth : Int)+delta,n⟩
  else none

-- All instructions between save and check have a recognized effect, preserve
-- X8, FP, and SP, and cannot call another routine.
def effect (w depth fp : Nat) : Option (List Window) := do
  let pair := w &&& 0xffc00000
  let rd := w%32
  let rn := (w >>> 5)%32
  if [0xad000000,0xa9000000,0x29000000].contains pair then
    let n : Nat := if pair = 0xad000000 then 16 else if pair = 0xa9000000 then 8 else 4
    return [← atBase rn depth fp ((n : Int)*sint ((w >>> 15)%128) 7) (2*n)]
  if w &&& 0xffe00c00 == 0x3c800000 then
    return [← atBase rn depth fp (sint ((w >>> 12)%512) 9) 16]
  if pair == 0xf9000000 then
    return [← atBase rn depth fp (8*((w >>> 10)%4096) : Nat) 8]
  -- Fixed SP and FP are never assigned in these ranges. STR operations
  -- above use non-writeback addressing, while LDP Q restores vector regs.
  let mutableScratch := rd != 8 && rd != 29 && rd != 31
  guard (pair == 0xad400000 || w == 0x6f00e400 ||
    ((w &&& 0x9f000000 == 0x90000000 || pair == 0x91000000) && mutableScratch) ||
    (w &&& 0xffc0001f == 0x7100001f) || (w &&& 0xff000010 == 0x54000000) ||
    (w &&& 0xff000000 == 0x35000000) || w >>> 26 == 5)
  return []

def body (ops : List Nat) (depth fp : Nat) : Option (List Window) := do
  return (← ops.mapM (fun w => effect w depth fp)).flatten

end Norito.Release.InitGuard
