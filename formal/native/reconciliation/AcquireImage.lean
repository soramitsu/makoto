import AcquireTypes

/-!
The two Apple ARM64 reservation routines. Scratch reserves the count
column through try_reserve_exact and the other seven through finish_grow.
Index the eight attempts in field order. The cleanup call and return
are the same words checked by the partial-reservation proof.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Acquire.Image
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option format.width 200

def scratchBase : Nat := 0x100007258
def reserveBase : Nat := 0x100001ab0
def growBase : Nat := 0x100039da8

def scratchWords : List Nat := [
  0xd10483ff,0xa90e6ffc,0xa90f57f6,0xa9104ff4,0xa9117bfd,0x910443fd,
  0x52800028,0xa900a3ff,0xd10123b4,0xa901ffff,0x52800109,0xa902ffe9,
  0xa903a7ff,0xa904ffff,0xa905ffe9,0xa906a7ff,0xa907ffff,0xa908ffe9,
  0xa909a7ff,0xa90affff,0xa90bffe8,0xb50000e1,0x92800008,0xb100051f,
  0x540008a0,0x9e670100,0x4e181d20,0x1400007a,0xaa0003f5,0xd10123a0,
  0xaa0103e3,0xd2800001,0x52800022,0xaa0303f3,0x52800024,0x52800025,
  0x9400cab0,0xf85b83a8,0xf100051f,0x54000081,0x3cc08280,0xaa1503e0,
  0x1400006b,0xf85c03a8,0xa900a3f3,0xaa1303e3,0xd10123a0,0xd2800001,
  0x52800102,0x52800104,0x52800105,0x9400caa1,0xf85b83a8,0xf100051f,
  0x54fffe40,0xf85c03a8,0xa90223f3,0xaa1303e3,0xd10123a0,0xd2800001,
  0x52800102,0x52800104,0x52800105,0x9400ca95,0xf85b83a8,0xf100051f,
  0x54fffcc0,0xf85c03a8,0xa903a3f3,0xaa1303e3,0xd10123a0,0xd2800001,
  0x52800102,0x52800104,0x52800105,0x9400ca89,0xb85b83a8,0x3707fb68,
  0x910023e8,0xf85c03a9,0xa90527f3,0x91018100,0xd2800001,0xaa1303e2,
  0x52800103,0x52800104,0x97ffe9c0,0xaa0003e8,0xaa0103e9,0xaa1303e1,
  0xaa1503e0,0xb100051f,0x54fff7a1,0xf9404be9,0xf94043e8,0xcb09010a,
  0xeb0a003f,0x54000289,0x6f00e400,0xab090033,0x54000622,0xaa0103f6,
  0xaa0003f5,0xf94047e2,0xd10123a0,0xaa0803e1,0xaa1303e3,0x52800104,
  0x52800105,0x9400ca67,0xf85b83a8,0xf100051f,0x54fff700,0xf85c03a8,
  0xa90823f3,0xaa1503e0,0xaa1603e1,0xf94057e9,0xf9404fe8,0xcb09010a,
  0xeb0a003f,0x54000289,0x6f00e400,0xab090033,0x54000322,0xaa0103f6,
  0xaa0003f5,0xf94053e2,0xd10123a0,0xaa0803e1,0xaa1303e3,0x52800104,
  0x52800105,0x9400ca4f,0xf85b83a8,0xf100051f,0x54fff400,0xf85c03a8,
  0xa909a3f3,0xaa1503e0,0xaa1603e1,0xf94063e9,0xf9405be8,0xcb09010a,
  0xeb0a003f,0x540003a9,0x6f00e400,0xab090033,0x54000183,0x3c808000,
  0x92800008,0xf9000008,0x910023e0,0x97ffe8d4,0xa9517bfd,0xa9504ff4,
  0xa94f57f6,0xa94e6ffc,0x910483ff,0xd65f03c0,0xaa0003f5,0xf9405fe2,
  0xd10123a0,0xaa0803e1,0xaa1303e3,0x52800024,0x52800025,0x9400ca2d,
  0xf85b83a8,0xf100051f,0x54ffefc0,0xf85c03a8,0xa90b23f3,0xaa1503e0,
  0x3cc883e0,0x3cc983e1,0xad040400,0x3cca83e0,0x3ccb83e1,0xad050400,
  0x3cc483e0,0x3cc583e1,0xad020400,0x3cc683e0,0x3cc783e1,0xad030400,
  0x3cc083e0,0x3cc183e1,0xad000400,0x3cc283e0,0x3cc383e1,0xad010400,
  0x17ffffda]

def reserveWords : List Nat := [
  0xaa0103e8,0xf9400001,0xcb080029,0xeb09005f,0x54000189,0xd10103ff,
  0xa9024ff4,0xa9037bfd,0x9100c3fd,0xab080053,0x54000103,0xd2800000,
  0xa9437bfd,0xa9424ff4,0x910103ff,0xd65f03c0,0x92800000,0xd65f03c0,
  0xaa0403e5,0xaa0303e4,0xaa0003f4,0xf9400402,0x910023e0,0xaa1303e3,
  0x9400e0a6,0xf94007e8,0xf100051f,0x54000061,0xa94107e0,0x17ffffef,
  0xf9400be8,0xa9002293,0x92800000,0x17ffffeb]

private def pair (op a b r bytes : Nat) :=
  op + bytes/8*32768 + b*1024 + r*32 + a
private def stp := pair 0xa9000000
private def ldp := pair 0xa9400000
private def ldr (d r bytes : Nat) := 0xf9400000 + bytes/8*1024 + r*32 + d
private def ldur (op d r bytes : Nat) := op + bytes*4096 + r*32 + d
private def addI (d r n : Nat) := 0x91000000 + n*1024 + r*32 + d
private def subI (d r n : Nat) := 0xd1000000 + n*1024 + r*32 + d
private def mov (d r : Nat) := 0xaa0003e0 + r*65536 + d
private def imm (d n : Nat) := 0x52800000 + n*32 + d
private def reg (op d x y : Nat) := op + y*65536 + x*32 + d
private def cmp (x y : Nat) := reg 0xeb000000 31 x y
private def adds := reg 0xab000000
private def sub := reg 0xcb000000
private def disp (bits src dst : Nat) := (dst + 2^bits - src) % 2^bits
private def cond (i dest cc : Nat) := 0x54000000 + disp 19 i dest * 32 + cc
private def jump (i dest : Nat) := 0x14000000 + disp 26 i dest
private def bl (base i dest : Nat) := 0x94000000 + disp 26 (base/4+i) (dest/4)

def sites : List Nat := [36,51,63,75,86,109,133,167]

def site (c : Nat) := sites[c]?.getD 0
def header (c : Nat) := 8 + 24*c

private def saved :=
  [subI 31 31 288,stp 28 27 31 224,stp 22 21 31 240,stp 20 19 31 256,
   stp 29 30 31 272,addI 29 31 272]

/-- Two slots consume three consecutive pair stores. XZR supplies
capacity and length. X8 or X9 supplies the empty pointer. -/
def initialization :=
  let regs := (List.range 8).flatMap fun c => [31,if width c = 1 then 8 else 9,31]
  (List.range 12).flatMap fun i =>
    let prep := match i with
      | 0 => [imm 8 1]
      | 1 => [subI 20 29 72]
      | 2 => [imm 9 8]
      | _ => []
    prep ++ [stp (regs[2*i]?.getD 0) (regs[2*i+1]?.getD 0) 31 (8+16*i)]

private def start :=
  [0xb5000001 + disp 19 21 28*32,0x92800008,0xb100051f,cond 24 93 0,
   0x9e670100,0x4e181d20,jump 27 149]

-- The result begins at FP-72 (SP+200), just after the last length.
private def result (c : Nat) :=
  [ldur 0xf8400000 8 29 (512-72),0xf100051f,cond (site c+3) 40 0,
   ldur 0xf8400000 8 29 (512-64),stp 19 8 31 (header c)]

private def early (c : Nat) :=
  let beginCall := if c = 0 then [mov 21 0,subI 0 29 72,mov 3 1]
    else [mov 3 19,subI 0 29 72]
  let finish := if c = 0 then
      [ldur 0xf8400000 8 29 (512-72),0xf100051f,cond 39 43 1,
       ldur 0x3cc00000 0 20 8,mov 0 21,jump 42 149,
       ldur 0xf8400000 8 29 (512-64),stp 19 8 31 (header c)]
    else if c = 3 then
      [ldur 0xb8400000 8 29 (512-72),0x37000008 + disp 14 77 40*32,addI 8 31 8,
       ldur 0xf8400000 9 29 (512-64),stp 19 9 31 (header c)]
    else result c
  beginCall ++ [0xd2800001,imm 2 (width c)] ++ (if c = 0 then [mov 19 3] else []) ++
    [imm 4 (width c),imm 5 (width c),bl scratchBase (site c) growBase] ++ finish

private def count :=
  [addI 0 8 (24*4),0xd2800001,mov 2 19,imm 3 (width 4),imm 4 (width 4),
   bl scratchBase (site 4) reserveBase,mov 8 0,mov 9 1,mov 1 19,mov 0 21,
   0xb100051f,cond 92 25 1]

private def late (c : Nat) :=
  let i := 93 + 24*(c-5)
  let base := header c
  let tail := c = 7
  let check :=
    [ldr 9 31 (base+16),ldr 8 31 base,sub 10 8 9,cmp 1 10,
     cond (i+4) (if tail then 174 else i+24) 9,0x6f00e400,adds 19 1 9]
  let carry := if tail then
      [cond 148 160 3] ++ Lifetime.Failure.setup ++
      [bl scratchBase 153 Lifetime.Image.base] ++ Lifetime.Failure.restore
    else [cond (i+7) 149 2,mov 22 1]
  check ++ carry ++
    [mov 21 0,ldr 2 31 (base+8),subI 0 29 72,mov 1 8,mov 3 19,
     imm 4 (width c),imm 5 (width c),bl scratchBase (site c) growBase] ++
    result c ++ [mov 0 21] ++ (if tail then [] else [mov 1 22])

def copyOffsets : List Nat := [128,160,64,96,0,32]

private def copy (d : Nat) :=
  [ldur 0x3cc00000 0 31 (8+d),ldur 0x3cc00000 1 31 (24+d),
   0xad000000 + d/16*32768 + 1024]

def scratch :=
  saved ++ initialization ++ start ++ (List.range 4).flatMap early ++ count ++
    [5,6,7].flatMap late ++ copyOffsets.flatMap copy ++ [jump 192 154]

def reserve :=
  [mov 8 1,ldr 1 0 0,sub 9 1 8,cmp 2 9,cond 4 16 9,
   subI 31 31 64,stp 20 19 31 32,stp 29 30 31 48,addI 29 31 48,
   adds 19 2 8,cond 10 18 3,0xd2800000,ldp 29 30 31 48,ldp 20 19 31 32,
   addI 31 31 64,0xd65f03c0,0x92800000,0xd65f03c0,
   mov 5 4,mov 4 3,mov 20 0,ldr 2 0 8,addI 0 31 8,mov 3 19,
   bl reserveBase 24 growBase,ldr 8 31 8,0xf100051f,cond 27 30 1,ldp 0 1 31 16,
   jump 29 12,ldr 8 31 16,stp 19 8 20 0,0x92800000,jump 33 12]

theorem matched : scratchWords = scratch ∧ reserveWords = reserve ∧
    scratchWords.length = 193 ∧ reserveWords.length = 34 := by decide +kernel

theorem frames : scratchWords.take 6 = Lifetime.Failure.prologue ∧
    (scratchWords.drop 149).take 11 = Lifetime.Failure.words ∧
    scratchBase = Lifetime.Failure.scratch ∧
    (scratchWords.drop 6).take 15 = initialization ∧
    (reserveWords.drop 5).take 4 =
      [subI 31 31 64,stp 20 19 31 32,stp 29 30 31 48,addI 29 31 48] ∧
    (reserveWords.drop 12).take 4 =
      [ldp 29 30 31 48,ldp 20 19 31 32,addI 31 31 64,0xd65f03c0] := by decide +kernel

theorem order : (List.range 8).map width = [1,8,8,8,8,8,8,1] ∧
    (List.range 8).map header = [8,32,56,80,104,128,152,176] ∧
    (List.range 8).map site = [36,51,63,75,86,109,133,167] ∧
    header 7 + 24 = 272 - 72 ∧ header 7 + 24 + 24 = 224 := by decide +kernel

-- The offsets for B, TBNZ, CBNZ and B.cond use different signed
-- fields. Decode every internal branch, including the backward ones.
private def target (i bits field : Nat) : Int :=
  let raw := field % 2^bits
  if raw < 2^(bits-1) then Int.ofNat (i+raw)
  else Int.ofNat (i+raw) - Int.ofNat (2^bits)

private def jumps (ws : List Nat) : List (Nat × Int) :=
  ws.zipIdx.filterMap fun (w,i) =>
    if w / 2^26 = 5 then some (i,target i 26 w)
    else if w / 2^24 = 0x37 then some (i,target i 14 (w/32))
    else if w / 2^24 = 0x54 ∨ w / 2^24 = 0xb5 then some (i,target i 19 (w/32))
    else none

theorem branches :
    jumps scratchWords = [(21,28),(24,93),(27,149),(39,43),(42,149),(54,40),(66,40),(77,40),
      (92,25),(97,117),(100,149),(112,40),(121,141),(124,149),(136,40),(145,174),
      (148,160),(170,40),(192,154)] ∧
    jumps reserveWords = [(4,16),(10,18),(27,30),(29,12),(33,12)] := by decide +kernel

def pc (base i : Nat) : Word := BitVec.ofNat 64 (base + 4*i)

def invoke (slide : Word) (ws : List Nat) (base i : Nat) :=
  ws[i]?.bind fun w => AdapterCall.bl w (slide + pc base i)

private theorem linked {ws : List Nat} {base i : Nat} {dest : Word}
    (link : (ws[i]?.bind fun w => AdapterCall.bl w (pc base i)) = some (dest,pc base (i+1)))
    (slide : Word) :
    invoke slide ws base i = some (slide + dest,slide + pc base (i+1)) := by
  unfold invoke
  cases h : ws[i]? with
  | none => rw [h] at link; cases link
  | some w =>
    rw [h] at link
    exact AdapterCall.relocate (w := w) (pc := pc base i) link slide

def callee (c : Nat) : Word := BitVec.ofNat 64 (if c = 4 then reserveBase else growBase)

theorem calls (slide : Word) {c : Nat} (hc : c < 8) :
    invoke slide scratchWords scratchBase (site c) =
      some (slide + callee c,slide + pc scratchBase (site c+1)) := by
  have all : ∀ j : Fin 8,
      (scratchWords[site j.val]?.bind fun w => AdapterCall.bl w (pc scratchBase (site j.val))) =
        some (callee j.val,pc scratchBase (site j.val+1)) := by decide +kernel
  exact linked (all ⟨c,hc⟩) slide

theorem reserveCall (slide : Word) :
    invoke slide reserveWords reserveBase 24 =
      some (slide + BitVec.ofNat 64 growBase,slide + pc reserveBase 25) :=
  linked (by decide +kernel) slide

#print axioms matched
#print axioms frames
#print axioms order
#print axioms branches
#print axioms calls
#print axioms reserveCall
end NiuePay.A64.Deferred.Capture.Projection.Acquire.Image
