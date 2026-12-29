let words : Array Nat := #@TABLE@
  let row := fun ok : Bool => words[((layout.val * 2 + failed.toNat) * 2 + marked.toNat) * 2 + ok.toNat]!
  let idle := row false
  let called := idle.testBit 3
  let reply := if called then callee (idle.testBit 4) heap pos else (false, pos, heap)
  let observed := row reply.1
  let actual := (if observed.testBit 0 then reply.2.1 else pos, observed.testBit 1, observed.testBit 2, observed / 32, if observed.testBit 3 then reply.2.2 else heap)
