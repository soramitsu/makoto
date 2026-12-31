register R1 : Word
type Word = bits(64)
bitfield FPSR_Type : bits(32) = { C : 31 }
struct TMState = {
  depth : bits(3),
  active : bool,
  Rt : int,
  nPC : Word
}
struct ProcState = { flag:Flag, tm : TMState, lo : bits(5) }
val Pair :
    forall 'n. (bits('n), bits(4)) ->
    (bits('n), bits(4))
val Code : bits(4) -> bits(4)
val Code : bits(4) -> bits(4)
