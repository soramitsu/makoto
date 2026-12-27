let w0 : Nat := @0
  let w1 : Nat := @1
  let w2 : Nat := @2
  let w3 : Nat := @3
  let pc : Int := @4
  let rd := fun (w : Nat) => w % 32
  let rn := fun (w : Nat) => (w >>> 5) % 32
  let sh := fun (w : Nat) => (w >>> 16) % 64
  let put := fun (r : Nat → BitVec 64) (d : Nat) (v : BitVec 64) (i : Nat) => if i = d then v else r i
  let sx19 := fun (x : Nat) => if x < 2^18 then (x : Int) else (x : Int) - 2^19
  let native := fun (r : Nat → BitVec 64) =>
    let r1 := put r (rd w0) (r (rn w0) >>> sh w0)
    let r2 := put r1 (rd w1) (r1 (rn w1) >>> sh w1)
    let imm := ((w2 >>> 10) % 4096) <<< (12 * ((w2 >>> 22) % 2))
    let r3 := put r2 (rd w2) (r2 (rn w2) + BitVec.ofNat 64 imm)
    let target := pc + 12 + 4 * sx19 ((w3 >>> 5) % 2^19)
    let take := if (w3 >>> 24) % 2 = 1 then r3 (rd w3) != 0 else r3 (rd w3) == 0
    (if take then target else pc + 16, r3)
  let reference := fun (r : Nat → BitVec 64) =>
    let rest := r @6 >>> 7
    let result := put (put (put r @5 (r @6 >>> 14)) @6 rest) @7 (r @7 + 1)
    (if (128 : BitVec 64) ≤ rest then pc else pc + 16, result)
  let valid := (w0 &&& 0xffc0fc00 == 0xd340fc00) && (w1 &&& 0xffc0fc00 == 0xd340fc00) &&
    (w2 &&& 0xff800000 == 0x91000000) && (w3 &&& 0xfe000000 == 0xb4000000) &&
    (rd w0 < 31) && (rn w0 < 31) && (rd w1 < 31) && (rn w1 < 31) &&
    (rd w2 < 31) && (rn w2 < 31) && (rd w3 < 31) &&
    (rd w0 != rd w1) && (rd w0 != rd w2) && (rd w1 != rd w2)
  valid = true ∧ native = reference ∧
    WellFounded (fun next prev => native prev = (pc, next))
