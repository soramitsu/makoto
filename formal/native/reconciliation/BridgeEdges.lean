import BridgeInit
import BoundaryResult

/-!
Classify the bounded caller's exits. The linked addresses identify
the calls and the unwinder stub. The checks stop at these transfers.
In particular they do not interpret a panic handler, a destructor,
the allocator, the unwinder or any page-relative constant data.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Bridge.Edges
open NiuePay.Batch ColumnMemory
open Boundary.Image (base caller)
open DeltaStream (Report)
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
set_option format.width 200

inductive Target where
  | scratch | countAssert | tupleAssert | badRefusal | zeroDivisor
  | reservationError | dropColumns | resumeUnwind

def address : Target → Nat
  | .scratch => 0x100007258
  | .countAssert => 0x10003a214
  | .tupleAssert => 0x100039c30
  | .badRefusal => 0x10003a304
  | .zeroDivisor => 0x10003a478
  | .reservationError => 0x10003a384
  | .dropColumns => 0x10000180c
  | .resumeUnwind => 0x10003e3f0

def sites : List (Nat × Target) := [
  (20,.scratch),(219,.dropColumns),(252,.countAssert),(258,.tupleAssert),
  (264,.badRefusal),(268,.zeroDivisor),(279,.reservationError),
  (282,.dropColumns),(284,.resumeUnwind),(287,.dropColumns),(289,.resumeUnwind)]

private def call (i : Nat) (t : Target) :=
  0x94000000 + (address t - (base + 4*i))/4

private def add (d n k : Nat) := 0x91000000 + 1024*k + 32*n + d
private def mov (d n : Nat) := 0xaa0003e0 + 65536*n + d
private def size (n : Nat) := 0x52800001 + 32*n
private def jump (i target : Nat) := 0x14000000 + (target-i)
private def cond (i target flag : Nat) := 0x54000000 + (target-i)*32 + flag

-- Each ADRP here addresses a higher page. The following ADD uses the
-- low twelve bits. The inputs are unslid virtual addresses.
private def ref (i r dest : Nat) :=
  let pages := dest/4096 - (base + 4*i)/4096
  [0x90000000 + pages%4*2^29 + pages/4*32 + r, add r r (dest%4096)]

private def cleanup (i : Nat) := [
  mov 19 0,add 0 31 224,call (i+2) .dropColumns,mov 0 19,call (i+4) .resumeUnwind]

def assemble :=
  ref 248 2 0x100050150 ++
  [0xd1000000 + 144*1024 + 29*32,add 1 31 416,call 252 .countAssert,jump 253 269] ++
  ref 254 2 0x100050048 ++ [add 0 31 224,add 1 31 416,call 258 .tupleAssert] ++
  ref 259 0 0x10003f582 ++ ref 261 2 0x100050168 ++
  [size 36,call 264 .badRefusal,jump 265 269] ++
  ref 266 0 0x1000502b8 ++ [call 268 .zeroDivisor,0xd4200020] ++
  [0x3d800000 + 416/16*1024 + 31*32] ++
  ref 271 0 0x100040dee ++ ref 273 3 0x1000502d0 ++ ref 275 4 0x100050030 ++
  [add 2 31 416,size 43,call 279 .reservationError] ++ cleanup 280 ++ cleanup 285

theorem matched : caller.drop 248 = assemble ∧ assemble.length = 42 := by decide +kernel

/-- Check the load and CMN before the reservation branch, the generator
zero-divisor edge, both batch-count failures, and the status and count
tests after drop. Both final failures enter the same tuple assertion. -/
theorem branches :
    (caller.drop 21).take 4 = [0xf9400000 + 416/8*1024 + 31*32 + 8,
      0x3cc00000 + 200*4096 + 19*32,0xb1000000 + 1024 + 8*32 + 31,cond 24 270 0] ∧
    caller[167]? = some (0xb4000000 + (266-167)*32 + 8) ∧
    caller[203]? = some (cond 203 248 1) ∧ caller[214]? = some (cond 214 259 2) ∧
    (caller.drop 224).take 4 = [0x72000000 + 7*1024 + 19*32 + 31,cond 225 254 1,
      0xeb000000 + 25*65536 + 28*32 + 31,cond 227 254 1] ∧
    caller[253]? = some (jump 253 269) ∧ caller[265]? = some (jump 265 269) := by
  decide +kernel

def pc (i : Nat) : Word := BitVec.ofNat 64 (base + 4*i)

private theorem targets :
    sites.all (fun t =>
      (caller[t.1]?.bind fun w => AdapterCall.bl w (pc t.1)) ==
        some (BitVec.ofNat 64 (address t.2),pc (t.1+1))) = true := by decide +kernel

theorem calls (slide : Word) (i : Nat) (t : Target) (site : (i,t) ∈ sites) :
    (caller[i]?.bind fun w => AdapterCall.bl w (slide + pc i)) =
      some (slide + BitVec.ofNat 64 (address t),slide + pc (i+1)) := by
  have unslid : (caller[i]?.bind fun w => AdapterCall.bl w (pc i)) =
      some (BitVec.ofNat 64 (address t),pc (i+1)) :=
    beq_iff_eq.mp (List.all_eq_true.mp targets _ site)
  cases h : caller[i]? with
  | none => rw [h] at unslid; cases unslid
  | some w =>
    rw [h] at unslid
    exact AdapterCall.relocate (w := w) (pc := pc i) unslid slide

def reserve (m : Memory) (sp : Word) : Option Nat := do
  let x8 ← read64 m (receipt sp)
  return if x8 + 1 = 0 then 270 else 25

theorem flag {m : Memory} {sp x8 : Word} (load : read64 m (receipt sp) = some x8) :
    reserve m sp = some 270 ↔ x8.toNat = 2^64-1 := by
  have eq : x8 + 1 = 0 ↔ x8.toNat = 2^64-1 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_add,show (1 : Word).toNat = 1 by rfl,
      show (0 : Word).toNat = 0 by rfl]
    omega
  simpa [reserve,load] using eq

theorem valid {m : Memory} {sp : Word} {v : Vectors} {b : Bases}
    (h : Pusher.LiveHeaders m (receipt sp) v b) (a : Allocated v b) (nz : b 0 ≠ 0) :
    reserve m sp = some 25 := by
  have load : read64 m (receipt sp) = some (BitVec.ofNat 64 (v 0).cap) := by
    apply littleEndian
    intro i hi
    simpa only [Nat.mul_zero,Nat.zero_add] using h.capacities 0 (by decide) i hi
  have fit : (b 0).toNat + (v 0).cap * 1 < 2^64 := a.fits 0 (by decide)
  have pos : (b 0).toNat ≠ 0 := fun no => nz (BitVec.eq_of_toNat_eq no)
  have ok : reserve m sp ≠ some 270 := by
    rw [ne_eq,flag load,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [reserve,load,Option.bind_eq_bind,Option.bind_some,Option.pure_def] at ok ⊢
  split
  · rename_i hit
    rw [if_pos hit] at ok
    exact absurd rfl ok
  · rfl

def next (x19 x28 x25 : Word) : Nat :=
  if x19.toNat % 256 ≠ 0 then 254 else if x28.toNat ≠ x25.toNat then 254 else 228

theorem timed {o : Report} {len : Nat} (size : len < 2^64) (count : o.accepted < 2^64)
    (x19 : Word) (code : x19.toNat % 256 = o.code % 256) :
    next x19 (Boundary.reg o.accepted) (Boundary.reg len) = 228 ↔
      Boundary.timed len o = some o.totals := by
  simp [next,code,Boundary.fits size,Boundary.fits count,Boundary.timed]
  split <;> simp_all

#print axioms matched
#print axioms branches
#print axioms calls
#print axioms flag
#print axioms valid
#print axioms timed
end NiuePay.A64.Deferred.Capture.Projection.Bridge.Edges
