def m_call.sf_target (pc off width : Nat) : Int :=
  let delta : Int := if off < 2^(width-1) then (off : Int) else (off : Int) - (2^width : Nat)
  (pc : Int) + 4*delta

def m_call.sf_slot (pc adrp ldr : Nat) : Int :=
  let off := ((adrp >>> 5) % 2^19)*4 + ((adrp >>> 29) % 4)
  let page : Int := if off < 2^20 then (off : Int) else (off : Int) - 2^21
  (pc/4096*4096 : Nat) + page*4096 + (8*((ldr >>> 10) % 4096) : Nat)

def m_call.sf_link (pc adrp ldr : Nat) (slot : Int) : Bool :=
  adrp &&& 0x9f00001f == 0x90000010 && ldr &&& 0xffc003ff == 0xf9400210 &&
    m_call.sf_slot pc adrp ldr == slot

def m_call.sf_word (rank imp : Nat → Nat) (protectedPc probe : Nat → Bool) (lo hi pc w : Nat) : Bool :=
  let next := pc+4 < hi
  let localTarget := fun (d : Int) => (lo : Int) ≤ d && d < (hi : Int) && !protectedPc d.toNat
  if w == 0xd65f03c0 then true
  else if w == 0xd63f0200 then probe pc && next
  else if w &&& 0x7c000000 == 0x14000000 then
    let d := m_call.sf_target pc (w % 2^26) 26
    let bl := w ≥ 2^31
    if d < 0 then false
    else if !bl && localTarget d then true
    else
      let dst := d.toNat
      let r := rank dst
      let terminal := imp dst
      let descent := 0 < r && r < rank lo
      if bl then (descent || terminal != 0) && (next || terminal == 2) else descent
  else if w &&& 0xff000010 == 0x54000000 || w &&& 0x7e000000 == 0x34000000 || w &&& 0x7e000000 == 0x36000000 then
    let width := if w &&& 0x7e000000 == 0x36000000 then 14 else 19
    localTarget (m_call.sf_target pc ((w >>> 5) % 2^width) width) && next
  else
    let group := (w >>> 25) % 16
    group != 10 && group != 11 && next

def m_call.sf_chunk (rank imp : Nat → Nat) (protectedPc probe : Nat → Bool) (lo hi pc count packed : Nat) : Bool :=
  (List.range count).all fun i => m_call.sf_word rank imp protectedPc probe lo hi (pc+i*4) ((packed >>> (32*i)) % 2^32)
