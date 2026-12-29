type Word = bits(64)
bitfield FPSCR_Type : bits(32) = {
  OTHER_QC : 11..9, QC : 27..26, QCA : 4..0
}
val A : Word -> int
val B : forall 'a, 'n in {1, 2, 3}, 'm. (int, bits(4), Word, bits(61)) -> bits(64)
val Fooz : (bits(1), bool) -> int
