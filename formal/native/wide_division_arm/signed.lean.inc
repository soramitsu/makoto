
def magnitudes (n d : Pair) : Pair × Pair := @0@
def finish (n d q : Pair) : Pair := @1@
theorem result (a b : BitVec 128) :
    let n := splitW a.toNat
    let d := splitW b.toNat
    let m := magnitudes n d
    ((select (leaf m.1 m.2)).flatMap (fun q =>
      select (wrapper a.toNat b.toNat (finish n d q)))).map asWords =
      [if b = 0 then (0,0) else (a.sdiv b,a.srem b)] := by
  exact linked_signed a b
