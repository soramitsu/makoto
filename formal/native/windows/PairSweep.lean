/- Supplemental executable regression for pair. No result from this test is
   used as a theorem premise. The driver supplies the entire linked file. -/
import Entries

namespace Windows

-- Enumerate two-byte streams first, then one byte and EOF, then empty input.
def checkPair (file : Option Image) (start stop : Nat) : IO Unit := do
  unless start < stop && stop ≤ 65793 do throw (IO.userError "bad input range")
  let mut statuses := ByteArray.empty
  for i in [start:stop] do
    let first := if i < 65536 then i / 256 else if i < 65792 then i % 256 else 23
    let second := if i < 65536 then i % 256 else 7
    let input := [if i < 65792 then Input.byte first else .eof,
                  if i < 65536 then Input.byte second else .eof]
    let some result := observe file {input} | throw (IO.userError s!"pair case {i} did not finish")
    unless result == ⟨[], (first + 256 - second) % 256, [], []⟩ do
      throw (IO.userError s!"pair case {i} failed with {repr result}")
    statuses := statuses.push result.status.toUInt8
  (← IO.getStdout).write statuses

end Windows
