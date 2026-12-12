import ReadSchedules
open Windows

#guard readFailure == ⟨[], 1, "read_byte: stdin read failed\n".toList.map Char.toNat, []⟩
#guard (ReadEvent.error 38).value 23 == some 23
#guard (ReadEvent.error 109).value 7 == some 7
#guard (ReadEvent.error 0).value 23 == none
#guard (ReadEvent.error 4294967295).value 23 == none
#guard (ReadEvent.byte 255).value 23 == some 255
#guard (ReadEvent.eof).value 7 == some 7

section
variable {file : Option Image} (octet : ∀ first : ReadEvent, ∀ tail : List Input,
  Checks file { input := first.input :: tail } (octetResult first.input (first.value 77)))
include octet

example : Checks file { input := [.error 38] } ⟨[], 77, [], []⟩ :=
  octet (.error 38) []

example : Checks file { input := [.error 4294967295, .byte 7] } readFailure :=
  octet (.error 4294967295) [.byte 7]

example : Checks file { input := [.byte 255] } ⟨[], 0, [], []⟩ :=
  octet (.byte 255) []
end
