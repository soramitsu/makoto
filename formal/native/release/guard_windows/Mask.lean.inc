def maskWidth (w store : Nat) : Option Nat := do
  guard (w &&& 0xffff03ff == 0x92400109 && store &&& 0xffe0fc1f == 0x3820680a && (store >>> 16)%32 == 9)
  let k := ((w >>> 10)%64)+1
  guard (k < 64)
  return 2^k
