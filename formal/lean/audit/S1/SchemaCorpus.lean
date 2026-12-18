import Schema

/- Exercise the decoder on complete compiler goldens in the Lean VM.
   Kernel proofs of byte identity for the release fixtures run separately. -/
open Makoto.S1 NativeProof.CoreJson

def main (files : List String) : IO Unit := do
  for file in files do
    let raw ← IO.FS.readFile file
    let some (tree,[]) := read raw.utf8ByteSize raw.toList
      | throw (IO.userError s!"unexpected canonical Core syntax in {file}")
    let some p := Schema.decode tree
      | throw (IO.userError s!"typed projection refused {file}")
    IO.println s!"Decoded {file} (functions={p.fns.length}, specs={p.specFns.length}, lemmas={p.lemmas.length})"
