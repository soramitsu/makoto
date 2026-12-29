∀ (layout : Fin 3) (failed marked ok : Bool),
  let native : Array Nat := #@TABLE@
  let row := native[((layout.val * 2 + failed.toNat) * 2 + marked.toNat) * 2 + ok.toNat]!
  let success := !failed && ok
  let mark := marked || (success && (layout.val == 1) && @LENGTH@)
  let compact := !failed && (@MODE@)
  row = success.toNat + 2*(!success).toNat + 4*mark.toNat + 8*(!failed).toNat + 16*compact.toNat
