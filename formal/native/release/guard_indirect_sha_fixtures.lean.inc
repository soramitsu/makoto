namespace Norito.Release.ShaFixtureGuards

def bits (w shift count : Nat) := (w >>> shift) % 2^count
def signed (value width : Nat) : Int :=
  if value < 2^(width-1) then value else (value : Int) - 2^width

/-- Resolve all writes of the actual instruction from its pre-instruction
base and register offset. Pair stores may write both adjacent lanes. -/
def rawStore (w : Nat) (base : Int) (index : Nat) : List (Int × Nat) := Id.run do
  let vector := bits w 26 1 == 1
  if bits w 22 1 != 0 then return []
  if w &&& 0x3a000000 == 0x28000000 then
    let width : Nat := if vector then 4 * 2^(bits w 30 2) else if bits w 31 1 == 1 then 8 else 4
    let mode := bits w 23 2
    let atByte := if mode == 1 then base else base + (width : Int) * signed (bits w 15 7) 7
    return [(atByte,width),(atByte+width,width)]
  let width := 2^(bits w 30 2 + if vector && bits w 23 1 == 1 then 4 else 0)
  if w &&& 0x3b000000 == 0x39000000 then
    return [(base+((width * bits w 10 12 : Nat) : Int), width)]
  if w &&& 0x3b000000 == 0x38000000 then
    if bits w 21 1 == 1 then
      return [(base+((index * (if bits w 12 1 == 1 then width else 1) : Nat) : Int), width)]
    let mode := bits w 10 2
    return [(if mode == 1 then base else base + signed (bits w 12 9) 9, width)]
  return []

def resolved (w : Nat) (trace : Int × Nat × List (Int × Nat)) :=
  rawStore w trace.1 trace.2.1 == trace.2.2

def callTarget (pc w : Nat) : Option Int :=
  if w >>> 26 == 37 then some (pc + 4 * signed (bits w 0 26) 26) else none

/-- The SHA-224 fixture passes its 28-byte result area in X8. -/
def resultX8 (w frame : Nat) : Option Int :=
  if w &&& 0xffc003ff == 0x910003e8 then some ((bits w 10 12 : Nat) - (frame : Int)) else none

end Norito.Release.ShaFixtureGuards
