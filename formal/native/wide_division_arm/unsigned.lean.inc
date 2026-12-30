
theorem result {n d : Nat} (hn : n < 2^128) (hd : d < 2^128) :
    (select (leaf (splitW n) (splitW d))).flatMap (fun q => select (wrapper n d q)) =
      [if d = 0 then (0,0) else (n/d,n%d)] := by
  exact linked_unsigned hn hd
